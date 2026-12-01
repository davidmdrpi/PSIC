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
WORK="$(mktemp -d /tmp/psic-netns.XXXXXX)"
PIDS=()
NAMESPACES=()
VETHS=()
PREFIX="p${WORK##*.}"
BRIDGE="$PREFIX-br"
bridge_created=false

cleanup() {
  for p in "${PIDS[@]}"; do kill "$p" 2>/dev/null || true; done
  for p in "${PIDS[@]}"; do wait "$p" 2>/dev/null || true; done
  for ns in "${NAMESPACES[@]}"; do ip netns del "$ns" 2>/dev/null || true; done
  for iface in "${VETHS[@]}"; do ip link del "$iface" 2>/dev/null || true; done
  if "$bridge_created"; then ip link del "$BRIDGE" 2>/dev/null || true; fi
  rm -rf "$WORK"
}
trap cleanup EXIT

ip link add "$BRIDGE" type bridge
bridge_created=true
ip link set "$BRIDGE" up
i=1
for h in "${HOSTS[@]}"; do
  ns="$PREFIX-$h"
  outer="$PREFIX-b$i"
  ip netns add "$ns"
  NAMESPACES+=("$ns")
  ip link add "$outer" type veth peer name "v-$h" netns "$ns"
  VETHS+=("$outer")
  ip link set "$outer" master "$BRIDGE" up
  ip -n "$ns" addr add "$NET.$i/24" dev "v-$h"
  ip -n "$ns" link set "v-$h" up
  ip -n "$ns" link set lo up
  ip -n "$ns" route add 224.0.0.0/4 dev "v-$h"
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
ip netns exec "$PREFIX-coord" "$PY" "$TB" coordinator --listen "$COORD" --rounds "$ROUNDS" \
  --group "$GROUP" --creds "$WORK/coord/creds-coordinator.json" \
  --disclose-key-file "$WORK/coord/disclose.keys" --json "$WORK/report.json" --wait 60 "$@" \
  > "$WORK/coordinator.out" &
CPID=$!
PIDS+=("$CPID")
sleep 0.5
ip netns exec "$PREFIX-bcast" "$PY" "$TB" broadcaster --coordinator "$COORD" --iface "$IP_bcast" \
  --creds "$WORK/bcast/creds-broadcaster.json" & PIDS+=($!)
for who in alice bob; do
  eval "ip_self=\$IP_$who"
  ip netns exec "$PREFIX-$who" "$PY" "$TB" participant --role "$who" --coordinator "$COORD" \
    --iface "$ip_self" --creds "$WORK/$who/creds-$who.json" --key-file "$WORK/$who/sampling.keys" \
    --ledger "$WORK/$who/ledger" & PIDS+=($!)
done
ip netns exec "$PREFIX-rec1" "$PY" "$TB" participant --role recorder --name recorder-bounded \
  --coordinator "$COORD" --iface "$IP_rec1" & PIDS+=($!)
ip netns exec "$PREFIX-rec2" "$PY" "$TB" participant --role recorder --name recorder-control \
  --strategy full --coordinator "$COORD" --iface "$IP_rec2" & PIDS+=($!)

set +e
wait "$CPID"; rc=$?
set -e
echo "hosts: coordinator $IP_coord, broadcaster $IP_bcast, alice $IP_alice, bob $IP_bob," \
     "recorder-bounded $IP_rec1, recorder-control $IP_rec2; multicast $GROUP"
cat "$WORK/coordinator.out"
if [ -n "${PSIC_NETNS_JSON:-}" ]; then cp "$WORK/report.json" "$PSIC_NETNS_JSON"; fi
exit "$rc"
