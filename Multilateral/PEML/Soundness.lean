/-
Probabilistic Epistemic Multilateral Logic (PEML): model theory and soundness.

Source: *Reasoning with Attitude*, §9.6, pp. 289–290. The book sketches the model theory
in a paragraph: over finite models `▵A` is true just in case `A` is true at more than half
of the worlds, moderate assertion of `A` is translated as `▵A` and moderate rejection as
`▵¬A`, and "the soundness argument from Chapter 4 can be straightforwardly extended". This
file carries that out, by the method used for EML: sentences `◇A`, `▵A` and `A ▵≥ B` are
opaque at a point, the rules correspond to conditions on the model as a whole, and a
starred subderivation is interpreted at a single point.

The book gives no semantic clause for the comparative. The one used here is counting:
`≾(A, B)` holds if `A` is true at no more points than `B`.
-/
import Multilateral.PEML.Calculus

namespace Multilateral.PEML

universe u w

variable {α : Type u}

open Formula

/-! ### Counting -/

section Counting

variable {ι : Type w}

/-- The number of points at which a condition holds. -/
noncomputable def cnt (P : ι → Prop) : ℕ := {x | P x}.ncard

/-- A condition holds at more than half of the points. -/
def Most (P : ι → Prop) : Prop := Nat.card ι < 2 * cnt P

variable [Finite ι] {P Q : ι → Prop}

theorem cnt_mono (h : ∀ x, P x → Q x) : cnt P ≤ cnt Q :=
  Set.ncard_le_ncard (fun x hx => h x hx) (Set.toFinite _)

theorem cnt_congr (h : ∀ x, P x ↔ Q x) : cnt P = cnt Q :=
  le_antisymm (cnt_mono fun x => (h x).1) (cnt_mono fun x => (h x).2)

theorem cnt_add_cnt_not (P : ι → Prop) : cnt P + cnt (fun x => ¬ P x) = Nat.card ι :=
  Set.ncard_add_ncard_compl {x | P x}

theorem cnt_le_card (P : ι → Prop) : cnt P ≤ Nat.card ι := by
  have := cnt_add_cnt_not P
  omega

omit [Finite ι] in
theorem cnt_of_forall (h : ∀ x, P x) : cnt P = Nat.card ι := by
  have e : {x | P x} = Set.univ := Set.eq_univ_of_forall h
  simp only [cnt, e, Set.ncard_univ]

theorem forall_of_card_le (h : Nat.card ι ≤ cnt P) : ∀ x, P x := by
  have e : {x | P x} = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rw [Set.ncard_univ]; exact h)
      (Set.toFinite _)
  intro x
  have hx : x ∈ {x | P x} := e ▸ Set.mem_univ x
  exact hx

theorem exists_of_cnt_pos (h : 0 < cnt P) : ∃ x, P x := by
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).1 h
  exact ⟨x, hx⟩

theorem cnt_pos_of_exists (h : ∃ x, P x) : 0 < cnt P :=
  (Set.ncard_pos (Set.toFinite _)).2 h

theorem cnt_eq_zero (h : ∀ x, ¬ P x) : cnt P = 0 := by
  by_contra hne
  obtain ⟨x, hx⟩ := exists_of_cnt_pos (Nat.pos_of_ne_zero hne)
  exact h x hx

theorem Most.exists (h : Most P) : ∃ x, P x :=
  exists_of_cnt_pos (by unfold Most at h; omega)

theorem Most.mono (h : ∀ x, P x → Q x) (hP : Most P) : Most Q := by
  have := cnt_mono h
  unfold Most at hP ⊢
  omega

omit [Finite ι] in
theorem Most.of_le (hP : Most P) (h : cnt P ≤ cnt Q) : Most Q := by
  unfold Most at hP ⊢
  omega

theorem most_of_forall [Nonempty ι] (h : ∀ x, P x) : Most P := by
  have hc := cnt_of_forall h
  have hpos : 0 < Nat.card ι := Nat.card_pos
  unfold Most
  omega

theorem not_most_and_most_not (h₁ : Most P) (h₂ : Most fun x => ¬ P x) : False := by
  have := cnt_add_cnt_not P
  unfold Most at h₁ h₂
  omega

/-- In a model with one point, "at more than half of the points" means "at the point". -/
theorem most_punit {p : Prop} : Most (fun _ : PUnit.{w + 1} => p) ↔ p := by
  constructor
  · rintro h
    obtain ⟨_, hp⟩ := h.exists
    exact hp
  · exact fun hp => most_of_forall fun _ => hp

end Counting

/-! ### Models -/

/-- A point of a model: a valuation of the atoms and of the opaque sentences. -/
structure Point (α : Type u) : Type u where
  /-- The atoms true at this point. -/
  val : α → Prop
  /-- Whether `◇A` counts as true at this point. -/
  dia : Formula α → Prop
  /-- Whether `▵A` counts as true at this point. -/
  prob : Formula α → Prop
  /-- Whether `A ▵≥ B` counts as true at this point. -/
  geq : Formula α → Formula α → Prop

namespace Formula

/-- Truth of a sentence at a point. -/
def ev (pt : Point α) : Formula α → Prop
  | atom p => pt.val p
  | neg A => ¬ ev pt A
  | and A B => ev pt A ∧ ev pt B
  | dia A => pt.dia A
  | prob A => pt.prob A
  | geq A B => pt.geq A B

end Formula

section Sat

variable {ι : Type w}

/-- Satisfaction in a model. Moderate assertion of `A`: `A` is true at more than half of
the points. Moderate rejection: false at more than half. `≾(A, B)`: `A` is true at no more
points than `B`. -/
def Sat (M : ι → Point α) : Concl α → Prop
  | .bot => False
  | .it (.sf .pos A) => ∀ x, A.ev (M x)
  | .it (.sf .neg A) => ∀ x, ¬ A.ev (M x)
  | .it (.sf .wrej A) => ∃ x, ¬ A.ev (M x)
  | .it (.sf .wass A) => ∃ x, A.ev (M x)
  | .it (.sf .mass A) => Most fun x => A.ev (M x)
  | .it (.sf .mrej A) => Most fun x => ¬ A.ev (M x)
  | .it (.cmp A B) => cnt (fun x => A.ev (M x)) ≤ cnt (fun x => B.ev (M x))

/-- What is true somewhere is possible everywhere. Needed for the `◇`-introductions, which
are allowed in starred subderivations. -/
def CLow (M : ι → Point α) : Prop := ∀ A, (∃ x, A.ev (M x)) → ∀ x, (M x).dia A

/-- The conditions for the rules excluded from starred subderivations: the
`◇`-eliminations, the `▵` rules and the comparative rules. -/
def CExact (M : ι → Point α) : Prop :=
  (∀ A, (∃ x, (M x).dia A) → ∃ x, A.ev (M x)) ∧
  (∀ A, ((Most fun x => A.ev (M x)) → ∀ x, (M x).prob A) ∧
    ((∃ x, (M x).prob A) → Most fun x => A.ev (M x))) ∧
  (∀ A B, (cnt (fun x => B.ev (M x)) ≤ cnt (fun x => A.ev (M x)) → ∀ x, (M x).geq A B) ∧
    ((∀ x, (M x).geq A B) → cnt (fun x => B.ev (M x)) ≤ cnt (fun x => A.ev (M x))))

variable {M : ι → Point α}

private theorem sat_insert {Γ : Set (Item α)} {φ : Item α} (hΓ : ∀ i ∈ Γ, Sat M i)
    (hφ : Sat M φ) : ∀ i ∈ insert φ Γ, Sat M i := by
  rintro i (rfl | hi)
  · exact hφ
  · exact hΓ i hi

/-- Strong items persist when a model is collapsed onto one of its points. -/
theorem Sat.collapse {φ : Item α} (hs : φ.Strong) (h : Sat M φ) (x : ι) :
    Sat (fun _ : PUnit.{w + 1} => M x) φ := by
  cases φ with
  | sf s A =>
    cases s with
    | pos => exact fun _ => h x
    | neg => exact fun _ => h x
    | wrej => exact hs.elim
    | wass => exact hs.elim
    | mass => exact hs.elim
    | mrej => exact hs.elim
  | cmp A B => exact hs.elim

theorem CLow.collapse (h : CLow M) (x : ι) : CLow (fun _ : PUnit.{w + 1} => M x) :=
  fun A ⟨_, hA⟩ _ => h A ⟨x, hA⟩ x

end Sat

/-- The main lemma: with both comparative rules excluded from starred subderivations,
every derivation is sound for finite models satisfying `CLow`, and `CExact` as well if the
derivation is not starred. -/
theorem sound_aux {S : System} {st : Bool} {Γ : Set (Item α)} {c : Concl α}
    (h : Deriv S st Γ c) (hS : S.geqIStar = false) :
    ∀ (ι : Type w) [Finite ι] [Nonempty ι] (M : ι → Point α), CLow M →
      (st = false → CExact M) → (∀ i ∈ Γ, Sat M i) → Sat M c := by
  induction h with
  | ax hφ => exact fun ι _ _ M _ _ hΓ => hΓ _ hφ
  | strongRej _ _ ih₁ ih₂ =>
    intro ι _ _ M hl hx hΓ
    exact ih₂ ι M hl hx hΓ (Classical.arbitrary ι) (ih₁ ι M hl hx hΓ _)
  | sr1s hΔ hs _ ih =>
    intro ι _ _ M hl _ hΓ x hA
    exact ih PUnit (fun _ => M x) (hl.collapse x) (fun h => nomatch h)
      (sat_insert (fun i hi => (hΓ i (hΔ hi)).collapse (hs i hi) x) (fun _ => hA))
  | sr2s hΔ hs _ ih =>
    intro ι _ _ M hl _ hΓ x
    by_contra hA
    exact ih PUnit (fun _ => M x) (hl.collapse x) (fun h => nomatch h)
      (sat_insert (fun i hi => (hΓ i (hΔ hi)).collapse (hs i hi) x) (fun _ => hA))
  | weakRej _ _ ih₁ ih₂ =>
    intro ι _ _ M hl hx hΓ
    obtain ⟨x, hA⟩ := ih₂ ι M hl hx hΓ
    exact hA (ih₁ ι M hl hx hΓ x)
  | sr1 _ ih =>
    intro ι _ _ M hl hx hΓ
    by_contra hc
    refine ih ι M hl hx (sat_insert hΓ ?_)
    intro x
    by_contra hA
    exact hc ⟨x, hA⟩
  | sr2 _ ih =>
    intro ι _ _ M hl hx hΓ x
    by_contra hA
    exact ih ι M hl hx (sat_insert hΓ ⟨x, hA⟩)
  | weakAss _ _ ih₁ ih₂ =>
    intro ι _ _ M hl hx hΓ
    obtain ⟨x, hA⟩ := ih₁ ι M hl hx hΓ
    exact ih₂ ι M hl hx hΓ x hA
  | sr3 _ ih =>
    intro ι _ _ M hl hx hΓ x hA
    exact ih ι M hl hx (sat_insert hΓ ⟨x, hA⟩)
  | sr4 _ ih =>
    intro ι _ _ M hl hx hΓ
    by_contra hc
    refine ih ι M hl hx (sat_insert hΓ ?_)
    intro x hA
    exact hc ⟨x, hA⟩
  | negNegI _ ih => exact fun ι _ _ M hl hx hΓ x hA => hA (ih ι M hl hx hΓ x)
  | negNegE _ ih =>
    intro ι _ _ M hl hx hΓ x
    by_contra hA
    exact ih ι M hl hx hΓ x hA
  | posNegI _ ih => exact fun ι _ _ M hl hx hΓ => ih ι M hl hx hΓ
  | posNegE _ ih => exact fun ι _ _ M hl hx hΓ => ih ι M hl hx hΓ
  | andI _ _ ih₁ ih₂ =>
    exact fun ι _ _ M hl hx hΓ x => ⟨ih₁ ι M hl hx hΓ x, ih₂ ι M hl hx hΓ x⟩
  | andE1 _ ih => exact fun ι _ _ M hl hx hΓ x => (ih ι M hl hx hΓ x).1
  | andE2 _ ih => exact fun ι _ _ M hl hx hΓ x => (ih ι M hl hx hΓ x).2
  | posDiaI _ ih => exact fun ι _ _ M hl hx hΓ => hl _ (ih ι M hl hx hΓ)
  | wassDiaI _ ih =>
    exact fun ι _ _ M hl hx hΓ => ⟨Classical.arbitrary ι, hl _ (ih ι M hl hx hΓ) _⟩
  | posDiaE _ ih =>
    exact fun ι _ _ M hl hx hΓ =>
      (hx rfl).1 _ ⟨Classical.arbitrary ι, ih ι M hl hx hΓ _⟩
  | wassDiaE _ ih => exact fun ι _ _ M hl hx hΓ => (hx rfl).1 _ (ih ι M hl hx hΓ)
  | modContr _ _ ih₁ ih₂ =>
    exact fun ι _ _ M hl hx hΓ =>
      not_most_and_most_not (ih₁ ι M hl hx hΓ) (ih₂ ι M hl hx hΓ)
  | sa3 _ ih => exact fun ι _ _ M hl hx hΓ => most_of_forall (ih ι M hl hx hΓ)
  | sa3s _ hΔ hs _ ih₁ ih₂ =>
    intro ι _ _ M hl hx hΓ
    refine Most.mono (fun x hA => ?_) (ih₁ ι M hl hx hΓ)
    exact ih₂ PUnit (fun _ => M x) (hl.collapse x) (fun h => nomatch h)
      (sat_insert (fun i hi => (hΓ i (hΔ hi)).collapse (hs i hi) x) (fun _ => hA))
      PUnit.unit
  | sa3sBot _ hΔ hs _ ih₁ ih₂ =>
    intro ι _ _ M hl hx hΓ
    obtain ⟨x, hA⟩ := (ih₁ ι M hl hx hΓ).exists
    exact ih₂ PUnit (fun _ => M x) (hl.collapse x) (fun h => nomatch h)
      (sat_insert (fun i hi => (hΓ i (hΔ hi)).collapse (hs i hi) x) (fun _ => hA))
  | sa4 _ ih => exact fun ι _ _ M hl hx hΓ => (ih ι M hl hx hΓ).exists
  | sa4s _ hΔ hs _ ih₁ ih₂ =>
    intro ι _ _ M hl hx hΓ
    obtain ⟨x, hA⟩ := ih₁ ι M hl hx hΓ
    refine ⟨x, most_punit.1 ?_⟩
    exact ih₂ PUnit (fun _ => M x) (hl.collapse x) (fun h => nomatch h)
      (sat_insert (fun i hi => (hΓ i (hΔ hi)).collapse (hs i hi) x) (most_punit.2 hA))
  | sa4sBot _ hΔ hs _ ih₁ ih₂ =>
    intro ι _ _ M hl hx hΓ
    obtain ⟨x, hA⟩ := ih₁ ι M hl hx hΓ
    exact ih₂ PUnit (fun _ => M x) (hl.collapse x) (fun h => nomatch h)
      (sat_insert (fun i hi => (hΓ i (hΔ hi)).collapse (hs i hi) x) (most_punit.2 hA))
  | posProbI _ ih => exact fun ι _ _ M hl hx hΓ => ((hx rfl).2.1 _).1 (ih ι M hl hx hΓ)
  | posProbE _ ih =>
    exact fun ι _ _ M hl hx hΓ =>
      ((hx rfl).2.1 _).2 ⟨Classical.arbitrary ι, ih ι M hl hx hΓ _⟩
  | massProbI _ ih =>
    exact fun ι _ _ M hl hx hΓ => most_of_forall (((hx rfl).2.1 _).1 (ih ι M hl hx hΓ))
  | massProbE _ ih =>
    exact fun ι _ _ M hl hx hΓ => ((hx rfl).2.1 _).2 (ih ι M hl hx hΓ).exists
  | wassProbI _ ih =>
    exact fun ι _ _ M hl hx hΓ =>
      ⟨Classical.arbitrary ι, ((hx rfl).2.1 _).1 (ih ι M hl hx hΓ) _⟩
  | wassProbE _ ih => exact fun ι _ _ M hl hx hΓ => ((hx rfl).2.1 _).2 (ih ι M hl hx hΓ)
  | massDiaI _ ih => exact fun ι _ _ M hl hx hΓ => most_of_forall (hl _ (ih ι M hl hx hΓ))
  | massDiaE _ ih => exact fun ι _ _ M hl hx hΓ => (hx rfl).1 _ (ih ι M hl hx hΓ).exists
  | massNegI _ ih => exact fun ι _ _ M hl hx hΓ => ih ι M hl hx hΓ
  | massNegE _ ih => exact fun ι _ _ M hl hx hΓ => ih ι M hl hx hΓ
  | mrejNegI _ ih =>
    exact fun ι _ _ M hl hx hΓ => Most.mono (fun _ hA hn => hn hA) (ih ι M hl hx hΓ)
  | mrejNegE _ ih =>
    exact fun ι _ _ M hl hx hΓ => Most.mono (fun _ hA => not_not.1 hA) (ih ι M hl hx hΓ)
  | cmpMpPos _ _ ih₁ ih₂ =>
    intro ι _ _ M hl hx hΓ
    refine forall_of_card_le ?_
    have h₁ := cnt_of_forall (ih₁ ι M hl hx hΓ)
    have h₂ := ih₂ ι M hl hx hΓ
    exact h₁ ▸ h₂
  | cmpMpMass _ _ ih₁ ih₂ =>
    exact fun ι _ _ M hl hx hΓ => (ih₁ ι M hl hx hΓ).of_le (ih₂ ι M hl hx hΓ)
  | cmpMpWass _ _ ih₁ ih₂ =>
    intro ι _ _ M hl hx hΓ
    exact exists_of_cnt_pos
      (lt_of_lt_of_le (cnt_pos_of_exists (ih₁ ι M hl hx hΓ)) (ih₂ ι M hl hx hΓ))
  | cmpCp hΔ hs _ ih =>
    intro ι _ _ M hl _ hΓ
    refine cnt_mono fun x hA => ?_
    exact ih PUnit (fun _ => M x) (hl.collapse x) (fun h => nomatch h)
      (sat_insert (fun i hi => (hΓ i (hΔ hi)).collapse (hs i hi) x) (fun _ => hA))
      PUnit.unit
  | @geqI st _ _ _ h _ ih =>
    intro ι _ _ M hl hx hΓ
    have hst : st = false := by
      rcases h with h | h
      · exact h
      · rw [hS] at h; cases h
    exact ((hx hst).2.2 _ _).1 (ih ι M hl hx hΓ)
  | geqE _ ih => exact fun ι _ _ M hl hx hΓ => ((hx rfl).2.2 _ _).2 (ih ι M hl hx hΓ)

/-! ### Standard models -/

section Standard

variable {ι : Type w}

/-- Truth in the standard model over a valuation `V`: `◇A` is true if `A` is true
somewhere, `▵A` if `A` is true at more than half of the points, and `A ▵≥ B` if `B` is
true at no more points than `A`. The parameter `e` lets `A ▵≥ B` be true at some extra
points; it is `fun _ => False` in the standard model proper. -/
def sev (V : ι → α → Prop) (e : ι → Prop) : Formula α → ι → Prop
  | .atom p, x => V x p
  | .neg A, x => ¬ sev V e A x
  | .and A B, x => sev V e A x ∧ sev V e B x
  | .dia A, _ => ∃ y, sev V e A y
  | .prob A, _ => Most fun y => sev V e A y
  | .geq A B, x => cnt (fun y => sev V e B y) ≤ cnt (fun y => sev V e A y) ∨ e x

/-- The model whose opaque sentences are valued as `sev` says. -/
def stdModel (V : ι → α → Prop) (e : ι → Prop) : ι → Point α :=
  fun x => ⟨V x, fun A => sev V e (.dia A) x, fun A => sev V e (.prob A) x,
    fun A B => sev V e (.geq A B) x⟩

theorem ev_std (V : ι → α → Prop) (e : ι → Prop) (A : Formula α) (x : ι) :
    A.ev (stdModel V e x) ↔ sev V e A x := by
  induction A with
  | atom p => exact Iff.rfl
  | neg A ih => exact not_congr ih
  | and A B ihA ihB => exact and_congr ihA ihB
  | dia A _ => exact Iff.rfl
  | prob A _ => exact Iff.rfl
  | geq A B _ _ => exact Iff.rfl

variable [Finite ι] (V : ι → α → Prop) (e : ι → Prop)

omit [Finite ι] in
theorem cLow_std : CLow (stdModel V e) :=
  fun A ⟨x, hx⟩ _ => ⟨x, (ev_std V e A x).1 hx⟩

theorem cExact_std (he : ∃ x, ¬ e x) : CExact (stdModel V e) := by
  have hc : ∀ A : Formula α,
      cnt (fun x => A.ev (stdModel V e x)) = cnt (fun x => sev V e A x) :=
    fun A => cnt_congr fun x => ev_std V e A x
  refine ⟨fun A ⟨_, y, hy⟩ => ⟨y, (ev_std V e A y).2 hy⟩, fun A => ⟨?_, ?_⟩,
    fun A B => ⟨?_, ?_⟩⟩
  · exact fun h _ => Most.mono (fun x => (ev_std V e A x).1) h
  · exact fun ⟨_, h⟩ => Most.mono (fun x => (ev_std V e A x).2) h
  · intro h x
    exact Or.inl (by rw [← hc A, ← hc B]; exact h)
  · intro h
    obtain ⟨x, hx⟩ := he
    rcases h x with h | h
    · rw [hc A, hc B]; exact h
    · exact absurd h hx

end Standard

/-- **Soundness of PEML** (p. 289–290): with both comparative rules excluded from starred
subderivations, what is derivable holds in every finite standard model of the
premisses. -/
theorem soundness {S : System} {Γ : Set (Item α)} {c : Concl α} (h : Γ ⊢[S] c)
    (hS : S.geqIStar = false) {ι : Type w} [Finite ι] [Nonempty ι] (V : ι → α → Prop)
    (e : ι → Prop) (he : ∃ x, ¬ e x) (hΓ : ∀ i ∈ Γ, Sat (stdModel V e) i) :
    Sat (stdModel V e) c :=
  sound_aux h hS ι (stdModel V e) (cLow_std V e) (fun _ => cExact_std V e he) hΓ

end Multilateral.PEML
