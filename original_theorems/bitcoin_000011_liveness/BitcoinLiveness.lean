import Spec.Cover
import Proof.Cover

/-!
Run existence for Appendix A. All predicates about runs use the original model.
A proposed outline fixes every send and hence every available item, even before
choosing a witness for any block. This separates block feasibility from relay.
-/
set_option autoImplicit false
namespace BitcoinLiveness
open Upgrade.Cover

variable {P : Protocol} {d : Disabling} {Δ b x : ℕ} {o : Outline P.Event P.Tx}
  {r q : Run P}

def Ready (P : Protocol) (o : Outline P.Event P.Tx) (s : ℕ) (t : P.Tx) : Prop :=
  P.pqc (P.backup o t) ∧ Makes o s t (P.backup o t)

/-- The right side of Switches, evaluated before selecting mined witnesses. -/
def send (P : Protocol) (d : Disabling) (Δ b : ℕ) (o : Outline P.Event P.Tx)
    (s : ℕ) (t : P.Tx) (w : P.Wit) : Prop :=
  ∃ e, P.called o t = some e ∧
    (s = e ∧ (e < b ∨ ¬ Ready P o s t) ∧ w = P.usual o t ∨
      (s = e ∧ b ≤ e ∨ s = b ∧ Pending o t b ∧ d.c < e + Δ) ∧
        Ready P o s t ∧ w = P.backup o t)

/-- Read-only view for computing Has, Spends and Nodes. Its dummy witness
    records block membership only. No legality of this view is assumed. -/
def view (P : Protocol) (d : Disabling) (Δ b : ℕ) (o : Outline P.Event P.Tx) : Run P where
  events := o.events
  sent := send P d Δ b o
  mined h t w := t ∈ o.block h ∧ w = P.usual o t

@[simp] theorem view_outline : (view P d Δ b o).outline = o := by
  simp [Run.outline, view]

/-- Everything required of an individual mined witness. -/
def Eligible (d : Disabling) (r : Run P) (h : ℕ) (t : P.Tx) (w : P.Wit) : Prop :=
  r.Spends h t w ∧ (d.c + d.valid < h → P.pqc w) ∧
  ∀ y, .preimage y ∈ P.items w → ∃ s ≤ h, .preimage y ∈ P.gets r.outline s

structure Feasible (P : Protocol) (d : Disabling) (Δ b : ℕ) (o : Outline P.Event P.Tx) : Prop where
  consistent : P.consistent o
  caused : ∀ h, ∀ v ∈ o.events h, ∀ y ∈ P.needs v, (view P d Δ b o).Has h (.preimage y)
  blocks : ∀ h, ∀ t ∈ o.block h, ∃ w, Eligible d (view P d Δ b o) h t w

def Fallback (P : Protocol) (b : ℕ) (o : Outline P.Event P.Tx) : Prop :=
  ∀ t e, P.called o t = some e → e < b ∨ ¬ Ready P o e t → Makes o e t (P.usual o t)

def Relay (P : Protocol) (d : Disabling) (Δ b : ℕ) (o : Outline P.Event P.Tx) : Prop :=
  ∃ held rival, Nodes d Δ (view P d Δ b o) held rival

/-- Mined witnesses themselves do not enter the history of disclosures. -/
theorem same_has (ho : r.outline = q.outline) (hs : r.sent = q.sent) : r.Has = q.Has := by
  funext h i
  cases i <;> simp only [Run.Has, Run.Seen, ho, hs]

theorem same_nodes (ho : r.outline = q.outline) (hs : r.sent = q.sent)
    {held rival} (n : Nodes d Δ r held rival) : Nodes d Δ q held rival := by
  have sp : r.Spends = q.Spends := by
    funext h t w
    simp only [Run.Spends, same_has ho hs]
  constructor
  · simpa only [sp] using n.origin
  · simpa only [ho, hs] using n.accept
  · simpa only [ho] using n.keep
  · exact n.evict
  · simpa only [sp] using n.rivals
  · simpa only [ho] using n.confirm

/-- The model permits a relation of mined witnesses. Include all eligible
    choices. Existence per block entry suffices to recover precisely o. -/
def realize (P : Protocol) (d : Disabling) (Δ b : ℕ) (o : Outline P.Event P.Tx) : Run P where
  events := o.events
  sent := send P d Δ b o
  mined h t w := t ∈ o.block h ∧ Eligible d (view P d Δ b o) h t w

theorem realized_outline (f : Feasible P d Δ b o) : (realize P d Δ b o).outline = o := by
  change Outline.mk o.events _ = o
  conv => rhs; change Outline.mk o.events o.block
  congr 1
  funext h
  ext t
  exact ⟨fun ⟨_, ht, _⟩ => ht, fun ht => (f.blocks h t ht).imp fun _ hw => ⟨ht, hw⟩⟩

theorem assemble (f : Feasible P d Δ b o) (u : Fallback P b o) (n : Relay P d Δ b o) :
    Disabled d Δ b (realize P d Δ b o) := by
  let a := realize P d Δ b o
  let v := view P d Δ b o
  have ho : a.outline = o := realized_outline f
  have eq : v.outline = a.outline := view_outline.trans ho.symm
  have hs : v.sent = a.sent := rfl
  have hh := same_has eq hs
  obtain ⟨held, rival, nodes⟩ := n
  change Disabled d Δ b a
  refine ⟨?_, fun _ _ _ m => m.2.2.1, ⟨held, rival, same_nodes eq hs nodes⟩, ?_⟩
  · constructor
    · rw [ho]; exact f.consistent
    · intro h z hz y hy
      rw [← hh]
      exact f.caused h z hz y hy
    · intro h t w m
      unfold Run.Spends
      rw [← hh]
      exact m.2.1
    · intro h t w y m
      rw [← eq]
      exact m.2.2.2 y
    · intro s t w sw
      rw [ho]
      obtain ⟨e, c, ⟨rfl, useU, rfl⟩ | ⟨whenB, can, rfl⟩⟩ := sw
      · exact ⟨u t _ c useU, _, c, .inl ⟨rfl, rfl⟩⟩
      refine ⟨can.2, e, c, .inr ⟨?_, rfl⟩⟩
      rcases whenB with ⟨rfl, _⟩ | ⟨rfl, ⟨⟨j, cj, lt⟩, _⟩, _⟩
      · exact le_rfl
      · rw [c] at cj
        cases cj
        exact lt.le
    · intro t e c
      rw [ho] at c
      by_cases k : e < b ∨ ¬ Ready P o e t
      · exact ⟨_, e, c, .inl ⟨rfl, k, rfl⟩⟩
      push Not at k
      exact ⟨_, e, c, .inr ⟨.inl ⟨rfl, k.1⟩, k.2, rfl⟩⟩
  · intro s t w
    rw [ho]
    exact Iff.rfl

theorem extract (D : Disabled d Δ b r) :
    Feasible P d Δ b r.outline ∧ Fallback P b r.outline ∧ Relay P d Δ b r.outline := by
  let v := view P d Δ b r.outline
  have ho : r.outline = v.outline := view_outline.symm
  have hs : r.sent = v.sent := by
    funext s t w
    exact propext (D.switches s t w)
  have hh := same_has ho hs
  obtain ⟨held, rival, nodes⟩ := D.nodes
  refine ⟨⟨D.legal.consistent, ?_, ?_⟩, ?_, held, rival, same_nodes ho hs nodes⟩
  · intro h z hz y hy
    exact hh ▸ D.legal.caused h z hz y hy
  · rintro h t ⟨w, m⟩
    refine ⟨w, ?_, D.cutoff h t w m, ?_⟩
    · change v.Spends h t w
      unfold Run.Spends
      rw [← hh]
      exact D.legal.valid h t w m
    · rw [view_outline]
      exact fun y => D.legal.learnt h t w y m
  · intro t e c k
    exact (D.legal.sends e t _ ((D.switches _ _ _).2 ⟨e, c, .inl ⟨rfl, k, rfl⟩⟩)).1

/-- Exact even for mixed pre- and post-switch histories and fallback sends. -/
theorem disabled_outline_iff :
    (∃ r : Run P, Disabled d Δ b r ∧ r.outline = o) ↔
      Feasible P d Δ b o ∧ Fallback P b o ∧ Relay P d Δ b o := by
  constructor
  · rintro ⟨r, D, rfl⟩
    exact extract D
  · rintro ⟨f, u, n⟩
    exact ⟨_, assemble f u n, realized_outline f⟩

/-! ## Eliminating the relay schedule after the switch -/

def Backups (P : Protocol) (o : Outline P.Event P.Tx) : Prop :=
  ∀ t e, P.called o t = some e → Ready P o e t

def Timely (P : Protocol) (Δ : ℕ) (o : Outline P.Event P.Tx) : Prop :=
  ∀ t e, P.called o t = some e → Settled o t (e + Δ)

/-- All calls are after ECC validity, at or after eviction and the switch.
    At least one call is required. -/
structure Post (P : Protocol) (d : Disabling) (b : ℕ) (o : Outline P.Event P.Tx) : Prop where
  active : ∃ t e, P.called o t = some e
  late : ∀ t e, P.called o t = some e → b ≤ e ∧ d.c + d.lag ≤ e ∧ d.c + d.valid < e

structure Plan (P : Protocol) (d : Disabling) (Δ b : ℕ) (o : Outline P.Event P.Tx) : Prop where
  post : Post P d b o
  feasible : Feasible P d Δ b o
  backups : Backups P o
  timely : Timely P Δ o

theorem sent_spend {s h : ℕ} {t : P.Tx} {w : P.Wit}
    (sw : r.sent s t w) (lt : s < h) (ok : P.completes t w) : r.Spends h t w := by
  refine ⟨ok, fun i hi => ?_⟩
  have seen : r.Seen h i := .inr ⟨s, lt, t, w, sw, hi⟩
  cases i
  · exact seen
  · exact .inl seen

/-- Hold each backup continuously from its call. No rivals are needed.
    The node rules allow continued holding after settlement. -/
theorem build_relay (a : Plan P d Δ b o) : Relay P d Δ b o := by
  classical
  let H : ℕ → P.Tx → Option P.Wit := fun h t =>
    if ∃ e, P.called o t = some e ∧ e ≤ h then some (P.backup o t) else none
  have standing (h : ℕ) (t : P.Tx) (w : P.Wit) (k : H h t = some w) :
      ∃ e, P.called o t = some e ∧ e ≤ h ∧ P.backup o t = w := by
    unfold H at k
    split at k
    · next he => exact ⟨he.choose, he.choose_spec.1, he.choose_spec.2, Option.some.inj k⟩
    · contradiction
  refine ⟨H, fun _ _ => none, ?_⟩
  constructor
  · intro h t w k
    obtain ⟨e, c, le, rfl⟩ := standing h t w k
    have ready := a.backups t e c
    exact sent_spend (s := e) ⟨e, c, .inr ⟨.inl ⟨rfl, (a.post.late t e c).1⟩, ready, rfl⟩⟩
      (by omega) ready.2.1
  · intro h t w sw _
    obtain ⟨e, c, act⟩ := sw
    have be := (a.post.late t e c).1
    have he : h = e := by
      rcases act with ⟨eq, _, _⟩ | ⟨(⟨eq, _⟩ | ⟨_, ⟨⟨j, cj, lt⟩, _⟩, _⟩), _, _⟩
      · exact eq
      · exact eq
      · rw [c] at cj
        cases cj
        omega
    exact .inr (.inl ⟨_, ite_eq_left ⟨e, c, he.ge⟩, fun _ _ => (a.backups t e c).1⟩)
  · intro h t w k
    obtain ⟨e, c, le, rfl⟩ := standing h t w k
    exact .inl (ite_eq_left ⟨e, c, by omega⟩)
  · intro h t w k _
    obtain ⟨e, c, _, rfl⟩ := standing h t w k
    exact (a.backups t e c).1
  · intro _ _ _ k
    cases k
  · intro t e s w c le _ _ _ _ _
    rw [view_outline] at c ⊢
    exact (a.timely t e c).mono (by omega)

theorem plan_disabled (a : Plan P d Δ b o) : Disabled d Δ b (realize P d Δ b o) := by
  apply assemble a.feasible _ (build_relay a)
  intro t e c k
  exact (k.elim (Nat.not_lt.mpr (a.post.late t e c).1) (fun h => h (a.backups t e c))).elim

/-- Existence includes an actual post-expiry call, PQC send and settlement.
    No safety, coverage, ancestor order or run-existence hypothesis is used. -/
theorem post_ecc_liveness_exists (a : Plan P d Δ b o) :
    ∃ r : Run P, Disabled d Δ b r ∧ r.outline = o ∧
      ∃ t e, d.c + d.valid < e ∧ P.called r.outline t = some e ∧
        r.sent e t (P.backup r.outline t) ∧ P.pqc (P.backup r.outline t) ∧
        Settled r.outline t (e + Δ) := by
  refine ⟨_, plan_disabled a, realized_outline a.feasible, ?_⟩
  rw [realized_outline a.feasible]
  obtain ⟨t, e, c⟩ := a.post.active
  obtain ⟨le, _, lt⟩ := a.post.late t e c
  exact ⟨t, e, lt, c, ⟨e, c, .inr ⟨.inl ⟨rfl, le⟩, a.backups t e c, rfl⟩⟩,
    (a.backups t e c).1, a.timely t e c⟩

/-- The deadline is forced in *every* such run. Only local backup
    availability is used. Ancestors are handled by well-founded induction. -/
theorem forced_deadline (D : Disabled d Δ b r) (ord : Ordered P)
    (post : Post P d b r.outline) (avail : Backups P r.outline) :
    Timely P Δ r.outline := by
  obtain ⟨held, rival, N⟩ := D.nodes
  have all : ∀ t e, P.called r.outline t = some e → Takes d Δ r held rival t e := fun t => by
    induction t using ord.founded.induction with
    | _ t ih =>
      intro e c
      obtain ⟨le, ev, _⟩ := post.late t e c
      have up : Rooted d r held rival t e := fun p an => by
        rcases ord.first r D.legal t e p c an with done | ⟨j, je, cj⟩
        · exact (done.takes (d := d) (Δ := Δ) (held := held) (rival := rival)).1
        · exact (ih p an j cj).1.mono je
      have sw : r.sent e t (P.backup r.outline t) :=
        (D.switches _ _ _).2 ⟨e, c, .inr ⟨.inl ⟨rfl, le⟩, avail t e c, rfl⟩⟩
      exact N.of_pqc c le_rfl up sw (avail t e c).1 (.inr ev) (fun _ _ _ => by omega)
  exact fun t e c => (all t e c).2

/-- Without global coverage the same conditions characterize runs on which
    the party can answer every call with a PQC backup. -/
theorem backup_run_iff (O : Ordered P) (post : Post P d b o) :
    (∃ r : Run P, Disabled d Δ b r ∧ r.outline = o ∧ Backups P r.outline) ↔
      Plan P d Δ b o := by
  constructor
  · rintro ⟨r, D, rfl, B⟩
    exact ⟨post, (extract D).1, B, forced_deadline D O post B⟩
  · intro a
    exact ⟨_, plan_disabled a, realized_outline a.feasible, by
      rw [realized_outline a.feasible]
      exact a.backups⟩

/-- A schedule-free necessary and sufficient test in the covered, ordered
    post-eviction regime. The forward implication needs only Covered.unaided. -/
theorem post_ecc_iff (C : Covered P) (O : Ordered P) (post : Post P d b o) :
    (∃ r : Run P, Disabled d Δ b r ∧ r.outline = o) ↔ Plan P d Δ b o := by
  constructor
  · rintro ⟨r, D, rfl⟩
    exact (backup_run_iff O post).mp ⟨r, D, rfl, C.unaided r D.legal⟩
  · exact fun a => ⟨_, plan_disabled a, realized_outline a.feasible⟩

theorem post_ecc_protocol_iff (C : Covered P) (O : Ordered P) :
    (∃ r : Run P, Disabled d Δ b r ∧ Post P d b r.outline) ↔
      ∃ o, Plan P d Δ b o := by
  constructor
  · rintro ⟨r, D, p⟩
    exact ⟨_, (post_ecc_iff C O p).mp ⟨r, D, rfl⟩⟩
  · rintro ⟨o, a⟩
    exact ⟨_, plan_disabled a, by rw [realized_outline a.feasible]; exact a.post⟩

theorem disabled_exists_iff :
    (∃ r : Run P, Disabled d Δ b r) ↔
    ∃ o, Feasible P d Δ b o ∧ Fallback P b o ∧ Relay P d Δ b o := by
  constructor
  · rintro ⟨r, D⟩
    exact ⟨_, extract D⟩
  · rintro ⟨o, f, u, n⟩
    exact ⟨_, assemble f u n⟩

/-! ## Composition with the Appendix A payout theorems -/

/-- Universal safety plus a paid execution with an actual post-expiry
    backup send. The witness has the prescribed outline. -/
def SafeLive (P : Protocol) (x : ℕ) (d : Disabling) (Δ b : ℕ)
    (o : Outline P.Event P.Tx) : Prop :=
  Safe P x d Δ b ∧ ∃ r : Run P, Disabled d Δ b r ∧ r.outline = o ∧ x ≤ P.payout r.outline ∧
    ∃ t e, d.c + d.valid < e ∧ P.called r.outline t = some e ∧
      r.sent e t (P.backup r.outline t) ∧ P.pqc (P.backup r.outline t) ∧
      Settled r.outline t (e + Δ)

theorem combine (a : Plan P d Δ b o) (safe : Safe P x d Δ b) : SafeLive P x d Δ b o := by
  obtain ⟨r, D, eq, act⟩ := post_ecc_liveness_exists a
  exact ⟨safe, r, D, eq, safe r D, act⟩

theorem notice_safe_live (a : Plan P d Δ b o) (C : Covered P) (O : Ordered P)
    (G : Guarantees P x Δ Δ) (bc : b ≤ d.c) (n : b + Δ ≤ d.c + 1)
    (nr : ¬ d.replace) (al : Alone P (¬ P.pqc ·)) (sh : d.Shields b) :
    SafeLive P x d Δ b o :=
  combine a (Upgrade.Cover.notice C O G bc n nr al sh)

theorem no_notice_safe_live {A : ℕ} (a : Plan P d Δ d.c o) (C : Covered P) (O : Ordered P)
    (G : Guarantees P x Δ A) (n : 2 * Δ ≤ A + 1) (lag : d.lag = 0) (nr : ¬ d.replace) :
    SafeLive P x d Δ d.c o :=
  combine a (Upgrade.Cover.no_notice C O G n lag nr)

theorem replacement_safe_live {n k : ℕ} (a : Plan P d Δ b o) (C : Covered P) (O : Ordered P)
    (G : Guarantees P x Δ (Δ + k)) (bc : d.c = b + n) (nk : Δ ≤ n + k + 1)
    (re : d.replace) (al : Alone P P.pqc) (sh : d.Shields b) :
    SafeLive P x d Δ b o :=
  combine a (Upgrade.Cover.replacement C O G bc nk re al sh)

/-! ## A family with an exact executable test

One transaction, called at 2. The usual and backup witnesses each contain
one distinct owned signature. "available" controls access to the backup
signature. The first permitted block is 3 + extra, with eventual inclusion
required. A payout of one depends on inclusion by 4.
-/
namespace Example

def policy (replace : Bool) : Disabling :=
  ⟨1, 1, replace = true, 0, fun _ => True⟩

noncomputable def reward (z : Outline Unit Unit) : ℕ := by
  classical
  exact if ∃ h ≤ 4, () ∈ z.block h then 1 else 0

noncomputable abbrev wallet (available : Bool) (extra : ℕ) : Protocol where
  Event := Unit
  Tx := Unit
  Wit := Bool
  Secret := Unit
  Key := Bool
  Msg := Unit
  items w i := i = .signature w ()
  pqc w := w = true
  completes _ _ := True
  conflict _ _ := False
  ancestor _ _ := False
  consistent z := (∃ h, () ∈ z.block h) ∧ ∀ h, () ∈ z.block h → 3 + extra ≤ h
  needs _ := ∅
  own _ := True
  oneTime _ := False
  given _ _ := ∅
  gets _ _ i := i = .signature false () ∨ available = true ∧ i = .signature true ()
  called _ _ := some 2
  usual _ _ := false
  backup _ _ := true
  payout := reward

def chain (extra : ℕ) : Outline Unit Unit where
  events _ := ∅
  block h _ := h = 3 + extra

variable {u z : Bool} {j : ℕ}

theorem usual_ok (o : Outline Unit Unit) (e : ℕ) :
    Makes (P := wallet u j) o e () false := by
  refine ⟨trivial, fun i hi => ⟨0, Nat.zero_le _, .inl hi⟩⟩

theorem backup_ok (o : Outline Unit Unit) : Backups (wallet true j) o := by
  intro t e _
  exact ⟨rfl, trivial, fun i hi => ⟨0, Nat.zero_le _, .inr ⟨rfl, hi⟩⟩⟩

theorem availability_iff (o : Outline Unit Unit) : Backups (wallet u j) o ↔ u = true := by
  constructor
  · intro k
    obtain ⟨_, _, h⟩ := (k () 2 rfl).2.2 (.signature true ()) rfl
    rcases h with bad | h
    · cases bad
    · exact h.1
  · rintro rfl
    exact backup_ok o

theorem post (o : Outline Unit Unit) : Post (wallet u j) (policy z) 0 o := by
  refine ⟨⟨(), 2, rfl⟩, ?_⟩
  intro t e c
  cases c
  exact ⟨by decide, show 1 + 1 ≤ 2 by decide, show 1 + 0 < 2 by decide⟩

theorem ordered : Ordered (wallet u j) :=
  ⟨⟨fun t => ⟨t, fun _ h => False.elim h⟩⟩, fun _ _ _ _ _ _ h => False.elim h⟩

theorem alone (K : Bool → Prop) : Alone (wallet u j) K := by
  intro r _ t e h w _ kw sp
  rcases sp.2 (.signature w ()) rfl with seen | no | ot
  · rcases seen with ⟨_, _, bad⟩ | ⟨s, lt, t', w', sw, hi⟩
    · exact False.elim bad
    · change Item.signature (Secret := Unit) w () = .signature w' () at hi
      cases hi
      exact ⟨s, lt, w, sw, kw⟩
  · exact (no trivial).elim
  · exact False.elim ot.1

theorem covered : Covered (wallet true j) := by
  refine ⟨fun r _ => backup_ok r.outline, ?_⟩
  intro r l
  apply Upgrade.Cover.harmless (fun q _ _ e _ => usual_ok q.outline e) l
  constructor
  · intro s t y _ h
    cases h
  · intro h k m m' _ ot
    exact False.elim ot
  · intro s t k m t' w _ _ _ _ _
    rfl

theorem guarantee : Guarantees (wallet u j) 1 2 2 := by
  intro r _ _ h settle
  have S : Settled r.outline () 4 := (settle () 2 rfl).elim id And.right
  obtain ⟨s, le, t, ht, _⟩ := S
  change 1 ≤ reward r.outline
  unfold reward
  rw [ite_eq_left (show ∃ s ≤ 4, () ∈ r.outline.block s from ⟨s, le, ht⟩)]

/-- Each parameter setting has an ordinary legal, unswitched execution. -/
def baseline (u : Bool) (j : ℕ) : Run (wallet u j) where
  events _ := ∅
  mined h _ w := h = 3 + j ∧ w = false
  sent s _ w := s = 2 ∧ w = false

theorem before : (baseline u j).Legal ∧ (baseline u j).Unswitched := by
  refine ⟨?_, ?_⟩
  · constructor
    · refine ⟨⟨3 + j, false, rfl, rfl⟩, ?_⟩
      rintro h ⟨w, eq, _⟩
      exact eq.ge
    · intro h v bad
      exact False.elim bad
    · rintro h t w ⟨rfl, rfl⟩
      exact sent_spend (s := 2) ⟨rfl, rfl⟩ (by omega) trivial
    · rintro h t w y _ bad
      cases bad
    · rintro s t w ⟨rfl, rfl⟩
      exact ⟨usual_ok _ _, 2, rfl, .inl ⟨rfl, rfl⟩⟩
    · intro t e c
      cases c
      exact ⟨false, rfl, rfl⟩
  · rintro s t w ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem feasible : Feasible (wallet true j) (policy z) 2 0 (chain j) := by
  constructor
  · exact ⟨⟨3 + j, rfl⟩, fun h (eq : h = 3 + j) => eq.ge⟩
  · intro h v bad
    exact False.elim bad
  · intro h t he
    change h = 3 + j at he
    subst h
    refine ⟨true, ?_, fun _ => rfl, ?_⟩
    · exact sent_spend (s := 2)
        ⟨2, rfl, .inr ⟨.inl ⟨rfl, by decide⟩, backup_ok (j := j) (chain j) t 2 rfl, rfl⟩⟩
        (by omega) trivial
    · intro y bad
      cases bad

theorem timely (hj : j ≤ 1) : Timely (wallet u j) 2 (chain j) := by
  intro t e c
  cases c
  exact ⟨3 + j, by omega, t, rfl, .inl rfl⟩

theorem plan (hj : j ≤ 1) : Plan (wallet true j) (policy z) 2 0 (chain j) :=
  ⟨post _, feasible, backup_ok _, timely hj⟩

/-- Once the mandatory block is past validity it needs the owned PQC
    signature. It can only have come from an earlier legal send. -/
theorem need_backup {r : Run (wallet u j)} (D : Disabled (policy z) 2 0 r) : u = true := by
  obtain ⟨h, w, m⟩ := D.legal.consistent.1
  have bound : 3 + j ≤ h := D.legal.consistent.2 h ⟨w, m⟩
  have pw : w = true := D.cutoff h () w m (show 1 + 0 < h by omega)
  obtain ⟨s, _, v, sw, hv⟩ := alone (· = true) r D.legal () 2 h w rfl pw (D.legal.valid h () w m)
  change v = true at hv
  subst v
  obtain ⟨_, _, g⟩ := (D.legal.sends s () true sw).1.2 (.signature true ()) rfl
  rcases g with bad | ok
  · cases bad
  · exact ok.1

theorem need_deadline {r : Run (wallet true j)} (D : Disabled (policy z) 2 0 r) : j ≤ 1 := by
  obtain ⟨s, le, t, ht, _⟩ := forced_deadline D ordered (post _) (backup_ok _) () 2 rfl
  have lo : 3 + j ≤ s := D.legal.consistent.2 s ht
  omega

/-- Executable decision procedure for this family, justified for unbounded
    runs and all natural extra delays by the equivalence below. -/
def live (available : Bool) (extra : ℕ) : Bool := available && decide (extra ≤ 1)

theorem live_iff : (∃ r : Run (wallet u j), Disabled (policy z) 2 0 r) ↔ live u j = true := by
  simp only [live, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r, D⟩
    have hu := need_backup D
    subst u
    exact ⟨rfl, need_deadline D⟩
  · rintro ⟨rfl, hj⟩
    exact ⟨_, plan_disabled (plan hj)⟩

theorem no_backup (z : Bool) : ¬ ∃ r : Run (wallet false 1), Disabled (policy z) 2 0 r := by
  rw [live_iff]
  decide

theorem no_relay (z : Bool) : ¬ ∃ r : Run (wallet true 2), Disabled (policy z) 2 0 r := by
  rw [live_iff]
  decide

/-- With no backup the usual ECC send is legal but no longer subject to
    accept. An empty relay schedule works. The block witness is the obstacle. -/
theorem backup_obstruction (z : Bool) :
    Timely (wallet false 1) 2 (chain 1) ∧
    Relay (wallet false 1) (policy z) 2 0 (chain 1) ∧
    ¬ Backups (wallet false 1) (chain 1) ∧
    ¬ Feasible (wallet false 1) (policy z) 2 0 (chain 1) := by
  have rel : Relay (wallet false 1) (policy z) 2 0 (chain 1) := by
    refine ⟨fun _ _ => none, fun _ _ => none, ?_⟩
    constructor
    · intro _ _ _ k
      cases k
    · intro h t w sw ok
      obtain ⟨e, c, act⟩ := sw
      cases c
      rcases act with ⟨rfl, _, rfl⟩ | ⟨_, can, _⟩
      · exact False.elim ((show ¬ (false = true ∨ 2 < 1) by decide) ok)
      · obtain ⟨_, _, bad | ⟨bad, _⟩⟩ := can.2.2 (.signature true ()) rfl <;> cases bad
    · intro _ _ _ k
      cases k
    · intro _ _ _ k
      cases k
    · intro _ _ _ k
      cases k
    · intro _ _ _ _ _ _ k
      cases k
  refine ⟨timely le_rfl, rel, ?_, fun f => no_backup z ⟨_, assemble f ?_ rel⟩⟩
  · rw [availability_iff]
    decide
  · exact fun _ e _ _ => usual_ok _ e

theorem relay_obstruction (z : Bool) :
    Feasible (wallet true 2) (policy z) 2 0 (chain 2) ∧
    Backups (wallet true 2) (chain 2) ∧ ¬ Relay (wallet true 2) (policy z) 2 0 (chain 2) := by
  refine ⟨feasible, backup_ok _, fun n => no_relay z ⟨_, assemble feasible ?_ n⟩⟩
  exact fun _ e _ _ => usual_ok _ e

theorem notice_paid : SafeLive (wallet true 1) 1 (policy false) 2 0 (chain 1) :=
  notice_safe_live (plan le_rfl) covered ordered guarantee (by decide) (by decide)
    (show ¬ (false = true) by decide) (alone _) (fun _ _ _ => trivial)

theorem replacement_paid : SafeLive (wallet true 1) 1 (policy true) 2 0 (chain 1) :=
  replacement_safe_live (n := 1) (k := 0) (plan le_rfl) covered ordered guarantee
    rfl (by decide) rfl (alone _) (fun _ _ _ => trivial)

/-- Stronger than settlement here: actual inclusion with the PQC signature. -/
theorem mined_and_paid (z : Bool) : ∃ r : Run (wallet true 1), Disabled (policy z) 2 0 r ∧
    r.sent 2 () true ∧ r.mined 4 () true ∧ (wallet true 1).payout r.outline = 1 := by
  have a : SafeLive (wallet true 1) 1 (policy z) 2 0 (chain 1) := by
    cases z
    · exact notice_paid
    · exact replacement_paid
  obtain ⟨_, r, D, eq, _, t, e, _, c, sw, _, _⟩ := a
  cases c
  have mem : () ∈ r.outline.block 4 := by rw [eq]; rfl
  obtain ⟨w, m⟩ := mem
  have pw : w = true := D.cutoff 4 () w m (show 1 + 0 < 4 by decide)
  subst w
  refine ⟨r, D, sw, m, ?_⟩
  change reward r.outline = 1
  unfold reward
  exact ite_eq_left ⟨4, le_rfl, true, m⟩

#eval [("on time", live true 1), ("no backup", live false 1), ("too late", live true 2)]
end Example

/- Kernel dependency audit, including all helper theorems. -/
#print axioms view_outline
#print axioms same_has
#print axioms same_nodes
#print axioms realized_outline
#print axioms assemble
#print axioms extract
#print axioms disabled_outline_iff
#print axioms sent_spend
#print axioms build_relay
#print axioms plan_disabled
#print axioms post_ecc_liveness_exists
#print axioms forced_deadline
#print axioms backup_run_iff
#print axioms post_ecc_iff
#print axioms post_ecc_protocol_iff
#print axioms disabled_exists_iff
#print axioms combine
#print axioms notice_safe_live
#print axioms no_notice_safe_live
#print axioms replacement_safe_live
#print axioms Example.usual_ok
#print axioms Example.backup_ok
#print axioms Example.availability_iff
#print axioms Example.post
#print axioms Example.ordered
#print axioms Example.alone
#print axioms Example.covered
#print axioms Example.guarantee
#print axioms Example.before
#print axioms Example.feasible
#print axioms Example.timely
#print axioms Example.plan
#print axioms Example.need_backup
#print axioms Example.need_deadline
#print axioms Example.live_iff
#print axioms Example.no_backup
#print axioms Example.no_relay
#print axioms Example.backup_obstruction
#print axioms Example.relay_obstruction
#print axioms Example.notice_paid
#print axioms Example.replacement_paid
#print axioms Example.mined_and_paid
end BitcoinLiveness
