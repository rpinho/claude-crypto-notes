import Lean.Elab.Command
import Lean.Util.CollectAxioms
import RingCT

/-! Verification script, kept outside the library so proofs require only Std. -/
open Lean RingCT

#print axioms Cyclic.zero_scale
#print axioms Cyclic.scale_zero
#print axioms Cyclic.sub_scale
#print axioms Cyclic.undo_scale
#print axioms Cyclic.scale_injective
#print axioms Cyclic.scalar_injective
#print axioms Cyclic.generator_bijective
#print axioms Tx.gap_zero_iff
#print axioms Cyclic.commit_add
#print axioms Cyclic.commitments_open
#print axioms Cyclic.balance_iff
#print axioms Cyclic.balance_binding_mod
#print axioms Cyclic.balance_binding
#print axioms Cyclic.conservation
#print axioms Cyclic.exact_masks_iff
#print axioms Cyclic.publicKey_injective
#print axioms Cyclic.imageAt_point_injective
#print axioms Cyclic.imageAt_scalar_injective
#print axioms Cyclic.double_spend_detection
#print axioms Cyclic.same_public_key
#print axioms reject_reuse
#print axioms Seven.prime_order
#print axioms Seven.group
#print axioms Seven.honest_payment
#print axioms Seven.binding_nonvacuous
#print axioms Seven.wraparound
#print axioms Seven.spend_nonvacuous
#print axioms Seven.injective_hash_is_insufficient

-- Include private helpers and generated declarations in the allowlist check.
run_cmd
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`RingCT).isPrefixOf m then
      for decl in data.constNames do
        for dep in ← collectAxioms decl do
          unless allowed.contains dep do
            throwError "{decl} depends on unexpected axiom {dep}"
        count := count + 1
      logInfo m!"Checked {data.constNames.size} declarations in {m}"
  if count == 0 then throwError "No project declarations found"
  logInfo m!"Axiom audit passed for {count} declarations."
