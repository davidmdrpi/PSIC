import PSIC

/-!
CI gate: every declaration in a `PSIC.*` module may depend only on the three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`). `lake build`
succeeds on proofs that use `sorry` (only a warning), on `native_decide`
(the `Lean.ofReduceBool` axiom) and on new `axiom` declarations; this check
fails on all three. Compiler-internal constants (`_cstage`, `_spec`, …) are
skipped: they are code-generation artifacts, not statements.

Run: `lake env lean scripts/AxiomCheck.lean` (exit status 1 on failure).
-/

open Lean Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Throw unless every name in `names` depends only on `allowedAxioms`. -/
def checkAxioms (names : List Name) : CommandElabM Unit := do
  let env ← getEnv
  -- One traversal with a shared visited set gives the union of all dependencies.
  let ((), st) := ((names.forM CollectAxioms.collect).run env).run {}
  let bad := st.axioms.filter (!allowedAxioms.contains ·)
  unless bad.isEmpty do
    let mut culprits : Array Name := #[]
    for n in names do
      let ((), s) := ((CollectAxioms.collect n).run env).run {}
      if s.axioms.any (bad.contains ·) then culprits := culprits.push n
    throwError "disallowed axioms {bad.toList} used by {culprits.toList.take 20}"

/-- Every non-internal declaration whose module is `PSIC` or `PSIC.*`. -/
def psicDeclarations : CommandElabM (List Name) := do
  let env ← getEnv
  return env.constants.toList.filterMap fun (n, _) =>
    match env.getModuleIdxFor? n with
    | some i => if (`PSIC).isPrefixOf (env.header.moduleNames[i.toNat]!) && !n.isInternal
        then some n else none
    | none => none

-- The gate itself.
#eval show CommandElabM Unit from do
  let ours ← psicDeclarations
  -- Guard against a vacuous pass (e.g. a broken import or module filter).
  for n in [``PSIC.RecordMAC.accepted_substitution, ``PSIC.RecordMAC.record_bsm,
      ``PSIC.RecordMAC.record_reuse, ``PSIC.StratifiedKey768.stratified_extractsQ,
      ``PSIC.KeyReuse.reuse_advantage_le, ``PSIC.DeploymentProfile.profile_bsm,
      ``PSIC.QuantumStorage.blocks133_quantum,
      ``PSIC.ActiveComposition.real_sub_ideal_le, ``PSIC.ActiveRecord.one_step,
      ``PSIC.ActiveRecord.active_distance, ``PSIC.ActiveRecord.active_confidentiality,
      ``PSIC.ActiveRecord.lifetime_integrity] do
    unless ours.contains n do throwError "axiom check: {n} is not among the checked declarations"
  checkAxioms ours
  logInfo m!"axiom check passed: {ours.length} PSIC declarations use only {allowedAxioms}"

-- Canaries: the gate must reject `sorry` and `native_decide`. (The `sorry`
-- warning below is expected.)
theorem axiomCheckCanarySorry : (2 : ℕ) + 2 = 5 := sorry
theorem axiomCheckCanaryNative : (2 : ℕ) + 2 = 4 := by native_decide

#eval show CommandElabM Unit from do
  for n in [``axiomCheckCanarySorry, ``axiomCheckCanaryNative] do
    let caught ← try checkAxioms [n]; pure false catch _ => pure true
    unless caught do throwError "axiom check self-test: {n} was not rejected"
  logInfo "axiom check self-test passed: sorry and native_decide are rejected"
