#!/usr/bin/env bash
# Run the PSIC testbed with every role on its own "host": a Linux network
# namespace with its own network stack and address, all joined by a bridge
# (a virtual LAN switch). The broadcast is UDP multicast across the bridge.
#
#   sudo scripts/netns_lab.sh [ROUNDS] [extra coordinator args...]
#
# Needs root and iproute2. This is one kernel, not separate machines: it
# exercises addressing, multicast routing and the cross-host entry points,
# not real link loss or clock skew.
set -euo pipefail
ROUNDS="${1:-3}"; shift || true
HERE="$(cd "$(dirname "$0")" && pwd)"
PY="${PYTHON:-python3}"
TB="$HERE/psic_testbed.py"
NET=10.77.0
GROUP=239.255.80.73:47300
HOSTS=(coord bcast alice bob rec1 rec2)
# Per-run names (interface names are limited to 15 characters), so concurrent
# runs never share, and cleanup removes only what this invocation created.
RUN="$(od -An -N2 -tx2 /dev/urandom | tr -d ' ')"
BR="psicbr$RUN"
WORK="$(mktemp -d /tmp/psic-netns.XXXXXX)"
PIDS=()
CREATED_NS=()
CREATED_LINKS=()

cleanup() {
  for p in "${PIDS[@]}"; do kill "$p" 2>/dev/null || true; done
  for ns in "${CREATED_NS[@]}"; do ip netns del "$ns" 2>/dev/null || true; done
  for l in "${CREATED_LINKS[@]}"; do ip link del "$l" 2>/dev/null || true; done
  rm -rf "$WORK"
}
trap cleanup EXIT

ip link add "$BR" type bridge && CREATED_LINKS+=("$BR")
ip link set "$BR" up
i=1
for h in "${HOSTS[@]}"; do
  ns="psic-$RUN-$h"
  ip netns add "$ns" && CREATED_NS+=("$ns")
  ip link add "v$RUN$h" type veth peer name "b$RUN$h" && CREATED_LINKS+=("b$RUN$h")
  ip link set "b$RUN$h" master "$BR" up
  ip link set "v$RUN$h" netns "$ns"
  ip -n "$ns" addr add "$NET.$i/24" dev "v$RUN$h"
  ip -n "$ns" link set "v$RUN$h" up
  ip -n "$ns" link set lo up
  ip -n "$ns" route add 224.0.0.0/4 dev "v$RUN$h"
  eval "IP_${h}=$NET.$i"
  i=$((i + 1))
done

# Credentials and keys, then each host gets only what its role holds.
"$PY" "$TB" keygen --out "$WORK/all" --keys "$ROUNDS" > /dev/null
for h in "${HOSTS[@]}"; do mkdir -m 700 "$WORK/$h"; done
cp "$WORK/all/creds-coordinator.json" "$WORK/coord/"
cp "$WORK/all/creds-broadcaster.json" "$WORK/bcast/"
cp "$WORK/all/creds-alice.json" "$WORK/all/sampling.keys" "$WORK/alice/"
cp "$WORK/all/creds-bob.json" "$WORK/all/sampling.keys" "$WORK/bob/"
cp "$WORK/all/sampling.keys" "$WORK/coord/disclose.keys"   # test only: key disclosure to recorders

COORD="$IP_coord:7400"
ip netns exec "psic-$RUN-coord" "$PY" "$TB" coordinator --listen "$COORD" --rounds "$ROUNDS" \
  --group "$GROUP" --creds "$WORK/coord/creds-coordinator.json" \
  --disclose-key-file "$WORK/coord/disclose.keys" --json "$WORK/report.json" --wait 60 "$@" \
  > "$WORK/coordinator.out" &
CPID=$!
PIDS+=("$CPID")   # an interrupted run also stops the coordinator
sleep 0.5
ip netns exec "psic-$RUN-bcast" "$PY" "$TB" broadcaster --coordinator "$COORD" --iface "$IP_bcast" \
  --creds "$WORK/bcast/creds-broadcaster.json" & PIDS+=($!)
for who in alice bob; do
  eval "ip_self=\$IP_$who"
  ip netns exec "psic-$RUN-$who" "$PY" "$TB" participant --role "$who" --coordinator "$COORD" \
    --iface "$ip_self" --creds "$WORK/$who/creds-$who.json" --key-file "$WORK/$who/sampling.keys" \
    --ledger "$WORK/$who/ledger" & PIDS+=($!)
done
ip netns exec "psic-$RUN-rec1" "$PY" "$TB" participant --role recorder --name recorder-bounded \
  --coordinator "$COORD" --iface "$IP_rec1" & PIDS+=($!)
ip netns exec "psic-$RUN-rec2" "$PY" "$TB" participant --role recorder --name recorder-control \
  --strategy full --coordinator "$COORD" --iface "$IP_rec2" & PIDS+=($!)

set +e
wait "$CPID"; rc=$?
set -e
echo "run $RUN (bridge $BR, namespaces psic-$RUN-*)"
echo "hosts: coordinator $IP_coord, broadcaster $IP_bcast, alice $IP_alice, bob $IP_bob," \
     "recorder-bounded $IP_rec1, recorder-control $IP_rec2; multicast $GROUP"
cat "$WORK/coordinator.out"
if [ -n "${PSIC_NETNS_JSON:-}" ]; then cp "$WORK/report.json" "$PSIC_NETNS_JSON"; fi
exit "$rc"
