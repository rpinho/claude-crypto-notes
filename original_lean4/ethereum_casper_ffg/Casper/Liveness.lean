import Casper.Model

namespace Casper
variable {V : Type} {C : Committee V} {h k : History V}
variable {honest : V → Prop} {now : Nat} {a b : Checkpoint}

/-- The clock bounds all recorded targets. Only honest signers are required
to have cast well-formed votes and obeyed the two slashing conditions. -/
structure ValidState (C : Committee V) (h : History V) (honest : V → Prop)
    (now : Nat) : Prop where
  bounded : ∀ v p, h v p → epoch p.tgt ≤ now
  formed : ∀ v, honest v → ∀ p, h v p → p.Valid
  clean : ∀ v, honest v → ¬ Slashable h v
  registered : ∀ v, honest v → v ∈ C.members

/-- A historical condition only. No honest source epoch is ahead of
every justified checkpoint. No votes or links in a future state are assumed. -/
def Nondeadlocked (C : Committee V) (h : History V) (honest : V → Prop) : Prop :=
  ∀ v, honest v → ∀ p, h v p → ∃ j, Justified C h j ∧ epoch p.src ≤ epoch j

theorem nondeadlocked_of_justified_sources
    (rule : ∀ v, honest v → ∀ p, h v p → Justified C h p.src) :
    Nondeadlocked C h honest :=
  fun v hv p hp => ⟨p.src, rule v hv p hp, Nat.le_refl _⟩

def Highest (C : Committee V) (h : History V) (a : Checkpoint) : Prop :=
  Justified C h a ∧ ∀ j, Justified C h j → epoch j ≤ epoch a

theorem link_has_signer (link : Link C h a b) : ∃ v, h v ⟨a, b⟩ := by
  apply Classical.byContradiction
  intro none
  have zero : C.stake (fun _ => False) = 0 := by
    unfold Committee.stake
    induction C.members with
    | nil => rfl
    | cons v vs ih => simp [mass, ih]
  have q : Quorum C (fun _ => False) :=
    quorum_mono link.2 (fun v hv => none ⟨v, hv⟩)
  have pos : 0 < C.total := C.positive
  unfold Quorum at q
  omega

theorem ValidState.justified_bound (s : ValidState C h honest now)
    (ja : Justified C h a) : epoch a ≤ now := by
  cases ja with
  | root => exact Nat.zero_le _
  | step _ link =>
    obtain ⟨v, hv⟩ := link_has_signer link
    exact s.bounded v _ hv

theorem exists_highest (s : ValidState C h honest now) : ∃ a, Highest C h a := by
  have bound : ∀ j, Justified C h j → epoch j ≤ now := fun _ => s.justified_bound
  clear s
  induction now with
  | zero => exact ⟨genesis, .root, bound⟩
  | succ n ih =>
    by_cases hit : ∃ j, Justified C h j ∧ epoch j = n + 1
    · obtain ⟨j, hj, eq⟩ := hit
      exact ⟨j, hj, fun k hk => eq ▸ bound k hk⟩
    · apply ih
      intro j hj
      have ne : epoch j ≠ n + 1 := fun eq => hit ⟨j, hj, eq⟩
      have le := bound j hj
      omega

/-- One round adds exactly one common vote per honest signer. -/
def cast (h : History V) (honest : V → Prop) (q : Vote) : History V :=
  fun v p => h v p ∨ (honest v ∧ p = q)

theorem Justified.mono (ja : Justified C h a)
    (inc : ∀ v p, h v p → k v p) : Justified C k a := by
  induction ja with
  | root => exact .root
  | step _ link ih =>
    exact .step ih ⟨link.1, quorum_mono link.2 (fun v => inc v _)⟩

/-- A fresh target and a nondecreasing source epoch rule out all new
offenses, including both possible orders of the surrounding pair. -/
theorem safe_cast {q : Vote} {v : V} (old : ¬ Slashable h v)
    (fresh : ∀ p, h v p → epoch p.tgt < epoch q.tgt)
    (src : ∀ p, h v p → epoch p.src ≤ epoch q.src) :
    ¬ Slashable (cast h honest q) v := by
  rintro ⟨p, r, hp, hr, bad⟩
  rcases hp with hp | ⟨_, rfl⟩ <;> rcases hr with hr | ⟨_, rfl⟩
  · exact old ⟨p, r, hp, hr, bad⟩
  · rcases bad with ⟨_, eq⟩ | ⟨_, _, lt⟩
    · exact Nat.ne_of_lt (fresh _ hp) eq
    · exact Nat.lt_asymm (fresh _ hp) lt
  · rcases bad with ⟨_, eq⟩ | ⟨lt, _⟩
    · exact Nat.ne_of_lt (fresh _ hr) eq.symm
    · exact Nat.not_lt_of_ge (src _ hr) lt
  · rcases bad with ⟨ne, _⟩ | ⟨lt, _⟩
    · exact ne rfl
    · exact Nat.lt_irrefl _ lt

/-- Each round has a previously justified source and an honestly certified
link. The output is again a valid state from which voting can continue. -/
structure Round (C : Committee V) (honest : V → Prop) (h k : History V)
    (a b : Checkpoint) : Prop where
  votes : k = cast h honest ⟨a, b⟩
  source : Justified C h a
  link : Link C k a b
  target : Justified C k b
  valid : ValidState C k honest (epoch b)
  live : Nondeadlocked C k honest

theorem run_round (s : ValidState C h honest now) (nd : Nondeadlocked C h honest)
    (hq : Quorum C honest) (top : Highest C h a) (anc : Ancestor a b)
    (later : now < epoch b) :
    Round C honest h (cast h honest ⟨a, b⟩) a b := by
  let k := cast h honest ⟨a, b⟩
  have inc : ∀ v p, h v p → k v p := fun _ _ hp => .inl hp
  have good : Vote.Valid ⟨a, b⟩ :=
    ⟨anc, Nat.lt_of_le_of_lt (s.justified_bound top.1) later⟩
  have link : Link C k a b :=
    ⟨good, quorum_mono hq (fun _ hv => .inr ⟨hv, rfl⟩)⟩
  have jb := Justified.step (top.1.mono inc) link
  refine ⟨rfl, top.1, link, jb, ⟨?_, ?_, ?_, s.registered⟩, ?_⟩
  · rintro v p (hp | ⟨_, rfl⟩)
    · exact Nat.le_trans (s.bounded _ _ hp) (Nat.le_of_lt later)
    · exact Nat.le_refl _
  · rintro v hv p (hp | ⟨_, rfl⟩)
    · exact s.formed _ hv _ hp
    · exact good
  · intro v hv
    apply safe_cast (s.clean v hv) (fun p hp => Nat.lt_of_le_of_lt (s.bounded v p hp) later)
    intro p hp
    obtain ⟨j, jj, le⟩ := nd v hv p hp
    exact Nat.le_trans le (top.2 j jj)
  · rintro v hv p (hp | ⟨_, rfl⟩)
    · obtain ⟨j, jj, le⟩ := nd v hv p hp
      exact ⟨j, jj.mono inc, le⟩
    · exact ⟨a, top.1.mono inc, Nat.le_refl _⟩

/-- Two honest rounds suffice. Both targets lie beyond the old clock.
The newly finalized checkpoint was not even justified in the input. -/
theorem plausible_liveness (s : ValidState C h honest now)
    (nd : Nondeadlocked C h honest) (hq : Quorum C honest) :
    ∃ a b c h₁ h₂, Highest C h a ∧ epoch b = now + 1 ∧ epoch c = epoch b + 1 ∧
      Round C honest h h₁ a b ∧ Round C honest h₁ h₂ b c ∧
      ¬ Justified C h b ∧ Finalized C h₂ b ∧
      (∀ v p, h v p → h₂ v p) ∧ (∀ v, honest v → ¬ Slashable h₂ v) := by
  obtain ⟨a, top⟩ := exists_highest s
  -- The path tree permits extending the selected fork through skipped epochs.
  let b := a ++ List.replicate (now + 1 - epoch a) 0
  let c := b ++ [0]
  have eb : epoch b = now + 1 := by
    have le := s.justified_bound top.1
    simp only [b, epoch, List.length_append, List.length_replicate] at *
    omega
  have ec : epoch c = epoch b + 1 := by simp [epoch, c]
  have later : now < epoch b := by omega
  have r₁ := run_round s nd hq top (b := b) (List.prefix_append _ _) later
  have top' : Highest C (cast h honest ⟨a, b⟩) b :=
    ⟨r₁.target, fun _ => r₁.valid.justified_bound⟩
  have r₂ := run_round r₁.valid r₁.live hq top' (b := c)
    (List.prefix_append _ _) (by omega)
  refine ⟨a, b, c, _, _, top, eb, ec, r₁, r₂, ?_, .inr ⟨?_, c, r₂.link, ec⟩,
    fun _ _ hp => .inl (.inl hp), r₂.valid.clean⟩
  · exact fun jb => Nat.not_le_of_lt later (s.justified_bound jb)
  · exact r₁.target.mono (fun _ _ hp => .inl hp)

end Casper
