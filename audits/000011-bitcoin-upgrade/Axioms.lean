import Solution
import Proof.Shrincs.Correct
import Witness.Bytes
import Witness.Chain
import Witness.Cost
import Witness.Cover
import Witness.Dspr
import Witness.Malleability
import Witness.ManyKeys
import Witness.Penalty
import Witness.Reading
import Witness.Rival
import Witness.Sharing
import Witness.Shrincs
import Witness.SmallKeys
import Witness.Vectors
example : Upgrade.Challenge.cover_notice := Upgrade.Solution.cover_notice
example : Upgrade.Challenge.cover_no_notice := Upgrade.Solution.cover_no_notice
example : Upgrade.Challenge.cover_replacement := Upgrade.Solution.cover_replacement
example : Upgrade.Challenge.cover_second_part := Upgrade.Solution.cover_second_part
example : Upgrade.Challenge.sharing_authorizes := Upgrade.Solution.sharing_authorizes
example : Upgrade.Challenge.sharing_malleability := Upgrade.Solution.sharing_malleability
example : Upgrade.Challenge.many_keys := Upgrade.Solution.many_keys
example : Upgrade.Challenge.many_keys_quantum := Upgrade.Solution.many_keys_quantum
example : Upgrade.Challenge.shrincs_eps := Upgrade.Solution.shrincs_eps
example : Upgrade.Challenge.shrincs_many_keys := Upgrade.Solution.shrincs_many_keys
example : Upgrade.Challenge.shrincs_many_keys_quantum := Upgrade.Solution.shrincs_many_keys_quantum
example : Upgrade.Challenge.shrincs_addresses := Upgrade.Solution.shrincs_addresses
example : Upgrade.Challenge.shrincs_verifier := Upgrade.Solution.shrincs_verifier
example : Upgrade.Challenge.shrincs_signer := Upgrade.Solution.shrincs_signer
example : Upgrade.Challenge.dspr_classical := Upgrade.Solution.dspr_classical
example : Upgrade.Challenge.dspr_quantum := Upgrade.Solution.dspr_quantum
example : Upgrade.Challenge.dspr_bit_form := Upgrade.Solution.dspr_bit_form
example : Upgrade.Challenge.dspr_row_classical := Upgrade.Solution.dspr_row_classical
example : Upgrade.Challenge.dspr_row_quantum := Upgrade.Solution.dspr_row_quantum
example : Upgrade.Challenge.dspr_keys_classical := Upgrade.Solution.dspr_keys_classical
example : Upgrade.Challenge.dspr_keys_quantum := Upgrade.Solution.dspr_keys_quantum
#print axioms Upgrade.Solution.cover_notice
#print axioms Upgrade.Solution.cover_no_notice
#print axioms Upgrade.Solution.cover_replacement
#print axioms Upgrade.Solution.cover_second_part
#print axioms Upgrade.Solution.sharing_authorizes
#print axioms Upgrade.Solution.sharing_malleability
#print axioms Upgrade.Solution.many_keys
#print axioms Upgrade.Solution.many_keys_quantum
#print axioms Upgrade.Solution.shrincs_eps
#print axioms Upgrade.Solution.shrincs_many_keys
#print axioms Upgrade.Solution.shrincs_many_keys_quantum
#print axioms Upgrade.Solution.shrincs_addresses
#print axioms Upgrade.Solution.shrincs_verifier
#print axioms Upgrade.Solution.shrincs_signer
#print axioms Upgrade.Solution.dspr_classical
#print axioms Upgrade.Solution.dspr_bit_form
#print axioms Upgrade.Solution.dspr_row_classical
#print axioms Upgrade.Solution.dspr_keys_classical
#print axioms Upgrade.Solution.dspr_row_quantum_of
#print axioms Upgrade.Solution.dspr_quantum
#print axioms Upgrade.Solution.dspr_row_quantum
#print axioms Upgrade.Solution.dspr_keys_quantum
#print axioms Upgrade.Cover.Chain.able
#print axioms Upgrade.Cover.Chain.called_iff
#print axioms Upgrade.Cover.Chain.covered
#print axioms Upgrade.Cover.Chain.disabled
#print axioms Upgrade.Cover.Chain.foreign_parent
#print axioms Upgrade.Cover.Chain.guarantees
#print axioms Upgrade.Cover.Chain.makes
#print axioms Upgrade.Cover.Chain.ordered
#print axioms Upgrade.Cover.Chain.premises
#print axioms Upgrade.Cover.Chain.run_with_child
#print axioms Upgrade.Cover.Chain.settled_iff
#print axioms Upgrade.Cover.Penalty.First.unique
#print axioms Upgrade.Cover.Penalty.able
#print axioms Upgrade.Cover.Penalty.alone_ecc
#print axioms Upgrade.Cover.Penalty.alone_pqc
#print axioms Upgrade.Cover.Penalty.called_iff
#print axioms Upgrade.Cover.Penalty.covered
#print axioms Upgrade.Cover.Penalty.disabled
#print axioms Upgrade.Cover.Penalty.first_iff
#print axioms Upgrade.Cover.Penalty.guarantees
#print axioms Upgrade.Cover.Penalty.held_spends
#print axioms Upgrade.Cover.Penalty.loose_signature
#print axioms Upgrade.Cover.Penalty.makes_iff
#print axioms Upgrade.Cover.Penalty.ordered
#print axioms Upgrade.Cover.Penalty.pays_nothing
#print axioms Upgrade.Cover.Penalty.premises
#print axioms Upgrade.Cover.Penalty.quick
#print axioms Upgrade.Cover.Penalty.reused_key
#print axioms Upgrade.Cover.Penalty.revealed_preimage
#print axioms Upgrade.Cover.Penalty.run_exists
#print axioms Upgrade.Cover.Penalty.run_mined_late
#print axioms Upgrade.Cover.Penalty.run_takes_allowance
#print axioms Upgrade.Cover.Penalty.seen
#print axioms Upgrade.Cover.Penalty.sent_again
#print axioms Upgrade.Cover.Penalty.sent_ecc
#print axioms Upgrade.Cover.Penalty.settled_iff
#print axioms Upgrade.Cover.Penalty.shared_ecc
#print axioms Upgrade.Cover.Penalty.shared_pqc
#print axioms Upgrade.Cover.Penalty.short_allowance
#print axioms Upgrade.Cover.Penalty.short_notice
#print axioms Upgrade.Cover.Penalty.short_sum
#print axioms Upgrade.Cover.Penalty.spends_own
#print axioms Upgrade.Cover.Penalty.spends_sent
#print axioms Upgrade.Cover.Penalty.stolen
#print axioms Upgrade.Cover.Penalty.swept
#print axioms Upgrade.Cover.Penalty.uncovered
#print axioms Upgrade.Cover.Rival.called_iff
#print axioms Upgrade.Cover.Rival.disabled
#print axioms Upgrade.Cover.Rival.guarantees
#print axioms Upgrade.Cover.Rival.makes
#print axioms Upgrade.Cover.Rival.outbid_late
#print axioms Upgrade.Cover.Rival.premises
#print axioms Upgrade.Cover.Rival.run_outbid
#print axioms Upgrade.Cover.Rival.settled_iff
#print axioms Upgrade.Cover.Rival.shielded
#print axioms Upgrade.Cover.event_needs_secret
#print axioms Upgrade.Cover.held_as_rival
#print axioms Upgrade.Dspr.Witness.answers
#print axioms Upgrade.Dspr.Witness.blind_free
#print axioms Upgrade.Dspr.Witness.blind_odds
#print axioms Upgrade.Dspr.Witness.born_ket
#print axioms Upgrade.Dspr.Witness.classical_is_quantum
#print axioms Upgrade.Dspr.Witness.collect_cost
#print axioms Upgrade.Dspr.Witness.collect_run
#print axioms Upgrade.Dspr.Witness.ex_lone_eq
#print axioms Upgrade.Dspr.Witness.few_messages
#print axioms Upgrade.Dspr.Witness.game_eq
#print axioms Upgrade.Dspr.Witness.keys_blind
#print axioms Upgrade.Dspr.Witness.keys_cost
#print axioms Upgrade.Dspr.Witness.late_requests_lose
#print axioms Upgrade.Dspr.Witness.late_requests_refused
#print axioms Upgrade.Dspr.Witness.late_targets_lose
#print axioms Upgrade.Dspr.Witness.lone_ge
#print axioms Upgrade.Dspr.Witness.lone_iff
#print axioms Upgrade.Dspr.Witness.no_target
#print axioms Upgrade.Dspr.Witness.outcome
#print axioms Upgrade.Dspr.Witness.parameters
#print axioms Upgrade.Dspr.Witness.probe_wins
#print axioms Upgrade.Dspr.Witness.readAll_run
#print axioms Upgrade.Dspr.Witness.refusals
#print axioms Upgrade.Dspr.Witness.search_wins
#print axioms Upgrade.ManyKeys.Key.answer_verifies
#print axioms Upgrade.ManyKeys.Small.cost_each
#print axioms Upgrade.ManyKeys.Small.eps_key
#print axioms Upgrade.ManyKeys.Small.eps_one
#print axioms Upgrade.ManyKeys.Small.flat_digits_fall
#print axioms Upgrade.ManyKeys.Small.grind_one
#print axioms Upgrade.ManyKeys.Small.instNonemptyDrawBitsKey
#print axioms Upgrade.ManyKeys.Small.isLink
#print axioms Upgrade.ManyKeys.Small.live
#print axioms Upgrade.ManyKeys.Small.no_request_holds
#print axioms Upgrade.ManyKeys.Small.one_request_wins
#print axioms Upgrade.ManyKeys.Small.short_digest_falls
#print axioms Upgrade.ManyKeys.Small.sigma_key
#print axioms Upgrade.ManyKeys.Small.thief_passes
#print axioms Upgrade.ManyKeys.Small.usable_iff
#print axioms Upgrade.ManyKeys.Witness.check_cost
#print axioms Upgrade.ManyKeys.Witness.cost_each
#print axioms Upgrade.ManyKeys.Witness.cost_eval
#print axioms Upgrade.ManyKeys.Witness.cost_layer
#print axioms Upgrade.ManyKeys.Witness.cost_layers
#print axioms Upgrade.ManyKeys.Witness.cost_obind
#print axioms Upgrade.ManyKeys.Witness.cost_root
#print axioms Upgrade.ManyKeys.Witness.length_fxmss
#print axioms Upgrade.ManyKeys.Witness.length_xmss
#print axioms Upgrade.ManyKeys.Witness.mem_game
#print axioms Upgrade.ManyKeys.Witness.mem_play
#print axioms Upgrade.ManyKeys.Witness.play_cost
#print axioms Upgrade.ManyKeys.Witness.pr_one
#print axioms Upgrade.ManyKeys.Witness.qplay_cost
#print axioms Upgrade.ManyKeys.Witness.reader_wins
#print axioms Upgrade.ManyKeys.Witness.replay_passes
#print axioms Upgrade.ManyKeys.Witness.ret_readAll
#print axioms Upgrade.ManyKeys.Witness.reuse_forges
#print axioms Upgrade.ManyKeys.Witness.runs_bind
#print axioms Upgrade.ManyKeys.Witness.runs_pure
#print axioms Upgrade.ManyKeys.Witness.runs_queries
#print axioms Upgrade.ManyKeys.Witness.runs_query
#print axioms Upgrade.ManyKeys.Witness.shrincs_signs
#print axioms Upgrade.ManyKeys.Witness.size_chain
#print axioms Upgrade.ManyKeys.Witness.size_climb
#print axioms Upgrade.ManyKeys.Witness.size_fors
#print axioms Upgrade.ManyKeys.Witness.verify_cost
#print axioms Upgrade.ManyKeys.requests_refused
#print axioms Upgrade.ManyKeys.reuse_digits
#print axioms Upgrade.ManyKeys.unread_falls
#print axioms Upgrade.Sharing.Witness.allowed_types
#print axioms Upgrade.Sharing.Witness.any_key
#print axioms Upgrade.Sharing.Witness.both_vanish
#print axioms Upgrade.Sharing.Witness.clear
#print axioms Upgrade.Sharing.Witness.collision_needed
#print axioms Upgrade.Sharing.Witness.conditions_met
#print axioms Upgrade.Sharing.Witness.curve_signed_twice
#print axioms Upgrade.Sharing.Witness.desc_inj
#print axioms Upgrade.Sharing.Witness.describe_sound
#print axioms Upgrade.Sharing.Witness.describes
#print axioms Upgrade.Sharing.Witness.describes_unique
#print axioms Upgrade.Sharing.Witness.fits
#print axioms Upgrade.Sharing.Witness.fits₁
#print axioms Upgrade.Sharing.Witness.fits₂
#print axioms Upgrade.Sharing.Witness.forgery_needed
#print axioms Upgrade.Sharing.Witness.forms_pass
#print axioms Upgrade.Sharing.Witness.free_flags
#print axioms Upgrade.Sharing.Witness.leaf_opens
#print axioms Upgrade.Sharing.Witness.list_hash
#print axioms Upgrade.Sharing.Witness.once_of_one
#print axioms Upgrade.Sharing.Witness.once_per_key
#print axioms Upgrade.Sharing.Witness.once_run
#print axioms Upgrade.Sharing.Witness.once_wins
#print axioms Upgrade.Sharing.Witness.one_address
#print axioms Upgrade.Sharing.Witness.opens
#print axioms Upgrade.Sharing.Witness.opens_unique
#print axioms Upgrade.Sharing.Witness.parts_samples
#print axioms Upgrade.Sharing.Witness.passes_record
#print axioms Upgrade.Sharing.Witness.pr_pure
#print axioms Upgrade.Sharing.Witness.presents_unique
#print axioms Upgrade.Sharing.Witness.proposed
#print axioms Upgrade.Sharing.Witness.pushed_reference
#print axioms Upgrade.Sharing.Witness.record_bytes
#print axioms Upgrade.Sharing.Witness.refers
#print axioms Upgrade.Sharing.Witness.refused_counts
#print axioms Upgrade.Sharing.Witness.repeated_key
#print axioms Upgrade.Sharing.Witness.second_copy
#print axioms Upgrade.Sharing.Witness.separated
#print axioms Upgrade.Sharing.Witness.shared_key
#print axioms Upgrade.Sharing.Witness.sighash_0
#print axioms Upgrade.Sharing.Witness.sighash_1
#print axioms Upgrade.Sharing.Witness.sighash_10
#print axioms Upgrade.Sharing.Witness.sighash_11
#print axioms Upgrade.Sharing.Witness.sighash_12
#print axioms Upgrade.Sharing.Witness.sighash_13
#print axioms Upgrade.Sharing.Witness.sighash_14
#print axioms Upgrade.Sharing.Witness.sighash_2
#print axioms Upgrade.Sharing.Witness.sighash_3
#print axioms Upgrade.Sharing.Witness.sighash_4
#print axioms Upgrade.Sharing.Witness.sighash_5
#print axioms Upgrade.Sharing.Witness.sighash_6
#print axioms Upgrade.Sharing.Witness.sighash_7
#print axioms Upgrade.Sharing.Witness.sighash_8
#print axioms Upgrade.Sharing.Witness.sighash_9
#print axioms Upgrade.Sharing.Witness.signed_twice
#print axioms Upgrade.Sharing.Witness.single
#print axioms Upgrade.Sharing.Witness.toy_apart
#print axioms Upgrade.Sharing.Witness.unlisted
#print axioms Upgrade.Sharing.Witness.unused_sighash
#print axioms Upgrade.Sharing.Witness.var_sizes
#print axioms Upgrade.Sharing.Witness.variant
#print axioms Upgrade.Sharing.Witness.whole_tx
#print axioms Upgrade.Shrincs.addresses
#print axioms Upgrade.Shrincs.balanced_live
#print axioms Upgrade.Shrincs.bound_bytes
#print axioms Upgrade.Shrincs.echoes
#print axioms Upgrade.Shrincs.eps_figure
#print axioms Upgrade.Shrincs.fields_bytes
#print axioms Upgrade.Shrincs.gives_up
#print axioms Upgrade.Shrincs.instNonemptyDrawWordPruned
#print axioms Upgrade.Shrincs.live_of
#print axioms Upgrade.Shrincs.own_fxmssPath
#print axioms Upgrade.Shrincs.pruned_sigma
#print axioms Upgrade.Shrincs.pruned_unusable
#print axioms Upgrade.Shrincs.pruned_usable
#print axioms Upgrade.Shrincs.reads_address
#print axioms Upgrade.Shrincs.reads_secret
#print axioms Upgrade.Shrincs.standard_forms
#print axioms Upgrade.Shrincs.trace_digits
#print axioms Upgrade.Shrincs.trace_fors
#print axioms Upgrade.Shrincs.trace_key
#print axioms Upgrade.Shrincs.trace_sizes
#print axioms Upgrade.Shrincs.unbalanced_live
