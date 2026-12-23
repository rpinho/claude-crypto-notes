import Tower.Model

namespace Tower

theorem duration_strict {v w : Vote} (h : v.count < w.count) : v.duration < w.duration :=
  Nat.pow_lt_pow_right (by decide : 1 < 2) h

theorem bump_growth (v : Vote) (d : Nat) :
    (v.bump d).slot = v.slot ∧ v.deadline ≤ (v.bump d).deadline ∧
    ((v.count < d ∧ (v.bump d).count = v.count + 1 ∧
      (v.bump d).duration = v.duration * 2 ∧ v.deadline < (v.bump d).deadline) ∨
     (d ≤ v.count ∧ v.bump d = v)) := by
  by_cases h : v.count < d
  · have lt : v.duration < (v.bump d).duration :=
      duration_strict (by simp [Vote.bump, h])
    refine ⟨by simp [Vote.bump, h], ?_, Or.inl ⟨h, by simp [Vote.bump, h], ?_, ?_⟩⟩
    · simpa [Vote.deadline, Vote.bump, h] using Nat.le_of_lt lt
    · simp [Vote.duration, Vote.bump, h, Nat.pow_succ]
    · simpa [Vote.deadline, Vote.bump, h] using lt
  · simp [Vote.bump, h, Nat.le_of_not_lt h]

theorem pop_sub (s : Slot) (vs : Stack) : (pop s vs).Sublist vs := by
  induction vs with
  | nil => exact .slnil
  | cons v vs ih =>
    rw [pop]
    split
    · exact ih.cons _
    · exact List.Sublist.refl _

theorem pop_live {v : Vote} {vs : Stack} {s : Slot}
    (hv : v ∈ vs) (live : s ≤ v.deadline) : v ∈ pop s vs := by
  induction vs with
  | nil => contradiction
  | cons w ws ih =>
    rw [pop]
    split
    · rcases List.mem_cons.mp hv with rfl | h
      · rename_i expired
        exact False.elim (Nat.not_lt_of_ge live expired)
      · exact ih h
    · exact hv

theorem mem_reinforce {w : Vote} {vs : Stack} {d : Nat} (h : w ∈ reinforce d vs) :
    ∃ v ∈ vs, ∃ k, d ≤ k ∧ k < d + vs.length ∧ w = v.bump k := by
  induction vs generalizing d with
  | nil => contradiction
  | cons v vs ih =>
    rw [reinforce, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨v, by simp, d, Nat.le_refl _, by simp, h⟩
    · obtain ⟨u, hu, k, lo, hi, eq⟩ := ih h
      exact ⟨u, by simp [hu], k, by omega, by simp only [List.length_cons]; omega, eq⟩

theorem reinforce_index (d : Nat) (vs : Stack) (i : Nat) :
    (reinforce d vs)[i]? = vs[i]?.map (fun v => v.bump (d + i)) := by
  induction vs generalizing d i with
  | nil => simp [reinforce]
  | cons v vs ih =>
    cases i with
    | zero => simp [reinforce]
    | succ i => simp [reinforce, ih, Nat.add_assoc, Nat.add_comm 1 i]

/-- A retained entry at zero-based index i moves to depth i+2. -/
theorem step_growth {f c t s e u i v} (h : step f c t s e = some u)
    (hv : (retained t s)[i]? = some v) :
    ∃ w, u.votes[i+1]? = some w ∧ w.slot = v.slot ∧ v.deadline ≤ w.deadline ∧
      ((v.count < 2 + i ∧ w.count = v.count + 1 ∧
        w.duration = v.duration * 2 ∧ v.deadline < w.deadline) ∨
       (2 + i ≤ v.count ∧ w = v)) := by
  refine ⟨v.bump (2+i), ?_, bump_growth v _⟩
  rw [(step_spec h).2.2.2]
  simp [advance, reinforce_index, hv]

def Before (f : Tree) (v w : Vote) : Prop :=
  w.slot < v.slot ∧ v.count < w.count ∧ f.below w.slot v.slot = true

structure Well (f : Tree) (t : State) : Prop where
  bound : t.votes.length ≤ capacity
  counts : ∀ v ∈ t.votes, 1 ≤ v.count ∧ v.count ≤ capacity
  ordered : t.votes.Pairwise (Before f)
  rooted : ∀ r ∈ t.roots, ∀ v ∈ t.votes, r < v.slot ∧ f.below r v.slot = true

theorem well_empty (f : Tree) : Well f empty := by
  constructor <;> simp [empty]

theorem bump_order {f v w d k} (h : Before f v w) (hdk : d < k) :
    Before f (v.bump d) (w.bump k) := by
  unfold Before at *
  simp only [(bump_growth v d).1, (bump_growth w k).1]
  refine ⟨h.1, ?_, h.2.2⟩
  unfold Vote.bump
  split <;> split <;> (try simp only) <;> omega

theorem reinforce_order {f vs} (h : List.Pairwise (Before f) vs) (d : Nat) :
    (reinforce d vs).Pairwise (Before f) := by
  induction vs generalizing d with
  | nil => simp [reinforce]
  | cons v vs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    rw [reinforce, List.pairwise_cons]
    refine ⟨?_, ih tail _⟩
    intro w hw
    obtain ⟨u, hu, k, lo, _, rfl⟩ := mem_reinforce hw
    exact bump_order (head u hu) lo

@[simp] theorem reinforce_length (d : Nat) (vs : Stack) :
    (reinforce d vs).length = vs.length := by
  induction vs generalizing d <;> simp_all [reinforce]

theorem step_strict {f c t s e u} (h : step f c t s e = some u) :
    u.votes.head? = some ⟨s, 1⟩ ∧ ∀ v ∈ t.votes, v.slot < s := by
  obtain ⟨hn, _, _, rfl⟩ := step_spec h
  exact ⟨rfl, by simpa [newer, List.all_eq_true] using (Bool.and_eq_true_iff.mp hn).1⟩

theorem promote_order {f vs i old} (h : List.Pairwise (Before f) vs)
    (ho : vs[i]? = some old) : ∀ v ∈ vs.take i, Before f v old := by
  induction vs generalizing i with
  | nil => simp
  | cons v vs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem?_cons_succ] at ho
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
      simp only [List.take_succ_cons, List.mem_cons]
      rintro w (rfl | hw)
      · exact head old (List.mem_of_getElem? ho)
      · exact ih tail ho w hw

theorem step_well {f c t s e u} (ht : Well f t) (h : step f c t s e = some u) :
    Well f u := by
  have later := (step_strict h).2
  obtain ⟨hn, hl, _, rfl⟩ := step_spec h
  simp only [newer, lockOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hn hl
  have sub : ∀ v ∈ retained t s, v ∈ t.votes :=
    fun _ hv => (pop_sub s t.votes).subset (List.mem_of_mem_take hv)
  have ord := ht.ordered.sublist (pop_sub s t.votes)
  have rng : ∀ w ∈ reinforce 2 (retained t s), 1 < w.count ∧ w.count ≤ capacity := by
    intro w hw
    obtain ⟨v, hv, k, lo, hi, rfl⟩ := mem_reinforce hw
    have hc := ht.counts v (sub v hv)
    simp only [retained, List.length_take, capacity] at hi
    unfold Vote.bump
    split <;> simp only [capacity] at * <;> omega
  constructor
  · simp [advance, retained, capacity, Nat.min_le_left]
  · intro w hw
    change w ∈ (⟨s, 1⟩ : Vote) :: reinforce 2 (retained t s) at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · simp [capacity]
    · exact ⟨Nat.le_of_lt (rng w hw).1, (rng w hw).2⟩
  · apply List.pairwise_cons.mpr
    refine ⟨?_, reinforce_order ord.take 2⟩
    intro w hw
    have hw' := (rng w hw).1
    obtain ⟨v, hv, k, _, _, rfl⟩ := mem_reinforce hw
    exact ⟨by rw [(bump_growth v k).1]; exact later v (sub v hv), hw',
      by rw [(bump_growth v k).1]; exact hl.2 v (List.mem_of_mem_take hv)⟩
  · intro r hr w hw
    have rootInfo : (r < s ∧ f.below r s = true) ∧
        ∀ v ∈ retained t s, r < v.slot ∧ f.below r v.slot = true := by
      have prev (hp : r ∈ t.roots) :=
        And.intro (And.intro (hn.2 r hp) (hl.1 r hp))
          (show ∀ v ∈ retained t s, r < v.slot ∧ f.below r v.slot = true from
            fun v hv => ht.rooted r hp v (sub v hv))
      simp only [advance] at hr
      split at hr
      · rename_i old ho
        rcases List.mem_cons.mp hr with rfl | hr
        · have mem := List.mem_of_getElem? ho
          refine ⟨⟨later old ((pop_sub s t.votes).subset mem), hl.2 old mem⟩, ?_⟩
          intro v hv
          have p := promote_order ord ho v hv
          exact ⟨p.1, p.2.2⟩
        · exact prev hr
      · exact prev hr
    rcases List.mem_cons.mp hw with rfl | hw
    · exact rootInfo.1
    · obtain ⟨v, hv, k, _, _, rfl⟩ := mem_reinforce hw
      rw [(bump_growth v k).1]
      exact rootInfo.2 v hv

theorem run_well {f c t xs u} (ht : Well f t) (h : run f c t xs = some u) :
    Well f u := by
  induction xs generalizing t with
  | nil => cases h; exact ht
  | cons x xs ih =>
    obtain ⟨s,e⟩ := x
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, rest⟩ := h
    exact ih (step_well ht hv) rest

/-- Strictly increasing confirmation counts dominate one-based depth. -/
theorem depth_bound {f vs i v base} (ord : List.Pairwise (Before f) vs)
    (lo : ∀ w ∈ vs, base ≤ w.count) (hv : vs[i]? = some v) :
    base + i ≤ v.count := by
  induction vs generalizing i base with
  | nil => contradiction
  | cons w ws ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
      subst w
      exact lo v (by simp)
    | succ i =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp ord
      have lo' : ∀ u ∈ ws, base + 1 ≤ u.count :=
        fun u hu => Nat.lt_of_le_of_lt (lo w (by simp)) (head u hu).2.1
      have h := ih tail lo' (i := i) hv
      omega

/-- Promotion is possible only at the maximum confirmation count.
Each new root strictly extends every previous root. -/
theorem step_promotes {f c t s e u v} (ht : Well f t) (h : step f c t s e = some u)
    (full : (pop s t.votes)[capacity - 1]? = some v) :
    u.roots = v.slot :: t.roots ∧ v.count = capacity ∧
    ∀ r ∈ t.roots, r < v.slot ∧ f.below r v.slot = true := by
  have sub := pop_sub s t.votes
  have mem := sub.subset (List.mem_of_getElem? full)
  have depth := depth_bound (ht.ordered.sublist sub)
    (fun w hw => (ht.counts w (sub.subset hw)).1) full
  refine ⟨?_, Nat.le_antisymm (ht.counts v mem).2 (by simpa [capacity] using depth),
    fun r hr => ht.rooted r hr v mem⟩
  rw [(step_spec h).2.2.2]
  simp [advance, full]

end Tower
