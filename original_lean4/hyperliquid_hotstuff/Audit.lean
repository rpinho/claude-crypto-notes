import HotStuff
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open HotStuff

#print axioms Committee.intersection
#print axioms lockedQC_monotone
#print axioms Legal.no_evidence
#print axioms ThreeChain.barrier
#print axioms accountable_safety
#print axioms byzantine_lower_bound
#print axioms double_vote_safety
#print axioms safety
#print axioms safeNode_high
#print axioms Pacemaker.window
#print axioms Frame.run_valid
#print axioms safeNode_liveness
#print axioms extends_previous
#print axioms Execution.of_run
#print axioms Execution.liveness
#print axioms Examples.fair_rotation
#print axioms Examples.four_validator_witness
#print axioms Examples.exact_third_fork
#print axioms Examples.same_view_witness

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless (`HotStuff).isPrefixOf modName do continue
    count := count + 1
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "unexpected axiom {ax} in {name}"
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Axiom allowlist passed for {count} project declarations (including generated ones)."
