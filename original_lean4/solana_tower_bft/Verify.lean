import Tower

-- Model
#print axioms Tower.step_spec
#print axioms Tower.switch_required
-- Invariants
#print axioms Tower.duration_strict
#print axioms Tower.bump_growth
#print axioms Tower.pop_sub
#print axioms Tower.pop_live
#print axioms Tower.mem_reinforce
#print axioms Tower.reinforce_index
#print axioms Tower.step_growth
#print axioms Tower.well_empty
#print axioms Tower.bump_order
#print axioms Tower.reinforce_order
#print axioms Tower.reinforce_length
#print axioms Tower.step_strict
#print axioms Tower.promote_order
#print axioms Tower.step_well
#print axioms Tower.run_well
#print axioms Tower.depth_bound
#print axioms Tower.step_promotes
-- Audit
#print axioms Tower.root_persists
#print axioms Tower.advance_bound
#print axioms Tower.reinforce_mem
#print axioms Tower.protection_persists
#print axioms Tower.respects_protection
#print axioms Tower.valid_run_clean
#print axioms Tower.conflict_breaches
-- Safety
#print axioms Tower.weighted_overlap
#print axioms Tower.third_accountability
#print axioms Tower.switch_gt_third
#print axioms Tower.switch_overlap
#print axioms Tower.Replay.charge
#print axioms Tower.Replay.rooted_safety
#print axioms Tower.Replay.live_safety
#print axioms Tower.Replay.fresh_safety
#print axioms Tower.Replay.no_conflicting_confirmation
#print axioms Tower.Replay.optimistic_accountability
#print axioms Tower.Replay.switch_safety
-- Examples
#print axioms Tower.Examples.rebuild
#print axioms Tower.Examples.promotion
#print axioms Tower.Examples.switch_boundary
#print axioms Tower.Examples.tight_third
#print axioms Tower.Examples.tight_switch
#print axioms Tower.Examples.evidence_signed
#print axioms Tower.Examples.expired_counterexample

open Tower Tower.Examples

#eval "before pop, after pop, after reinforcement"
#eval trace [2,3,4]
#eval trace [2,3,4,7]
#eval trace [2,3,4,7,8]
#eval "32 accepted votes (roots, height, newest, oldest)"
#eval rootSummary
#eval "switch at deadline, insufficient stake, accepted switch"
#eval (step forks committee first 3 proof57, step forks committee first 4 proof50,
       step forks committee first 4 proof57)
#eval "total, initial backing, early conflicting signatures, early guilty"
#eval (committee.total, committee.stake (early.backing forks 1 1),
       committee.stake early.signed, committee.stake (early.guilty forks))
#eval "switch proof, guilty at seed, later conflicting signatures, later guilty"
#eval (committee.stake (alternative forks 1 4 proof57), committee.stake (seed.guilty forks),
       committee.stake late.signed, committee.stake (late.guilty forks))
