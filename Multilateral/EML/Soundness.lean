/-
Epistemic Multilateral Logic (EML): soundness with respect to S5.

Source: *Reasoning with Attitude*, Theorem 4.9.1, pp. 134–137.

The proof here is not the book's. The book rewrites a starred subderivation into one over
fresh atoms `c_Z` (Definition 4.9.3, Lemma 4.9.4) and then collapses an S5 model onto one
world. Here the same idea is carried out semantically. A *weak model* interprets `◇A` by
an arbitrary global proposition `D A` that is only required to hold when `A` is true
somewhere. That is all the `◇`-introduction rules can see, so derivations without
`◇`-eliminations are sound for weak models; and weak models, unlike S5 models, can be
collapsed onto a single point without disturbing the truth of any sentence there.
-/
import Multilateral.EML.Calculus
import Multilateral.EML.Semantics

namespace Multilateral.EML

universe u w

variable {α : Type u}

open Formula

/-! ### Weak models -/

namespace Formula

/-- Truth of a sentence given a valuation of the atoms and an interpretation `D` of the
sentences under `◇`. It depends on the point of evaluation only through its valuation. -/
def wEval (D : Formula α → Prop) (v : Valuation α) : Formula α → Prop
  | atom p => v p
  | neg A => ¬ wEval D v A
  | and A B => wEval D v A ∧ wEval D v B
  | dia A => D A

end Formula

/-- Satisfaction of a signed sentence in a weak model. -/
def WSat {ι : Type w} (D : Formula α → Prop) (V : ι → Valuation α) : Concl α → Prop
  | .bot => False
  | .sf ⟨.pos, A⟩ => ∀ x, A.wEval D (V x)
  | .sf ⟨.neg, A⟩ => ∀ x, ¬ A.wEval D (V x)
  | .sf ⟨.wrej, A⟩ => ∃ x, ¬ A.wEval D (V x)
  | .sf ⟨.wass, A⟩ => ∃ x, A.wEval D (V x)

/-- `D` is a lower bound for possibility: what is true somewhere is possible. This makes
the `◇`-introduction rules sound. -/
def LowerBound {ι : Type w} (D : Formula α → Prop) (V : ι → Valuation α) : Prop :=
  ∀ A, (∃ x, A.wEval D (V x)) → D A

/-- `D` is an upper bound for possibility: what is possible is true somewhere. This makes
the `◇`-elimination rules sound. -/
def UpperBound {ι : Type w} (D : Formula α → Prop) (V : ι → Valuation α) : Prop :=
  ∀ A, D A → ∃ x, A.wEval D (V x)

section

variable {ι : Type w} {D : Formula α → Prop} {V : ι → Valuation α}

private theorem wmodels_insert {Γ : Set (SFormula α)} {φ : SFormula α}
    (hΓ : ∀ ψ ∈ Γ, WSat D V ψ) (hφ : WSat D V φ) : ∀ ψ ∈ insert φ Γ, WSat D V ψ := by
  rintro ψ (rfl | hψ)
  · exact hφ
  · exact hΓ ψ hψ

/-- Strong sentences persist when a weak model is collapsed onto one of its points. -/
theorem WSat.collapse {φ : SFormula α} (hs : φ.Strong) (h : WSat D V φ) (x : ι) :
    WSat D (fun _ : PUnit.{w + 1} => V x) φ := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact fun _ => h x
  | neg => exact fun _ => h x
  | wrej => exact absurd hs (SFormula.not_strong_wrej A)
  | wass => exact absurd hs (SFormula.not_strong_wass A)

/-- Collapsing a weak model onto a point keeps `D` a lower bound. -/
theorem LowerBound.collapse (h : LowerBound D V) (x : ι) :
    LowerBound D (fun _ : PUnit.{w + 1} => V x) :=
  fun A ⟨_, hA⟩ => h A ⟨x, hA⟩

end

/-- The main lemma. Every derivation is sound for weak models in which `D` is a lower
bound for possibility, provided that, if the derivation may use `◇`-eliminations, `D` is
also an upper bound. -/
theorem sound_weak {m : Mode} {Γ : Set (SFormula α)} {c : Concl α} (h : Deriv m Γ c) :
    ∀ (ι : Type w) [Nonempty ι] (V : ι → Valuation α) (D : Formula α → Prop),
      LowerBound D V → (m = .full → UpperBound D V) → (∀ ψ ∈ Γ, WSat D V ψ) →
      WSat D V c := by
  induction h with
  | ax hφ => exact fun ι _ V D _ _ hΓ => hΓ _ hφ
  | strongRej _ _ ih₁ ih₂ =>
    intro ι _ V D hl hu hΓ
    exact ih₂ ι V D hl hu hΓ (Classical.arbitrary ι) (ih₁ ι V D hl hu hΓ _)
  | sr1s hΔ hs _ ih =>
    -- Collapse onto a point where `A` is true.
    intro ι _ V D hl _ hΓ x hx
    refine ih PUnit (fun _ => V x) D (hl.collapse x) (fun h => nomatch h) ?_
    exact wmodels_insert (fun ψ hψ => (hΓ ψ (hΔ hψ)).collapse (hs ψ hψ) x) (fun _ => hx)
  | sr2s hΔ hs _ ih =>
    -- Collapse onto a point where `A` is false.
    intro ι _ V D hl _ hΓ x
    by_contra hx
    refine ih PUnit (fun _ => V x) D (hl.collapse x) (fun h => nomatch h) ?_
    exact wmodels_insert (fun ψ hψ => (hΓ ψ (hΔ hψ)).collapse (hs ψ hψ) x) (fun _ => hx)
  | weakRej _ _ ih₁ ih₂ =>
    intro ι _ V D hl hu hΓ
    obtain ⟨x, hx⟩ := ih₂ ι V D hl hu hΓ
    exact hx (ih₁ ι V D hl hu hΓ x)
  | sr1 _ ih =>
    intro ι _ V D hl hu hΓ
    by_contra hc
    refine ih ι V D hl hu (wmodels_insert hΓ ?_)
    intro x
    by_contra hx
    exact hc ⟨x, hx⟩
  | sr2 _ ih =>
    intro ι _ V D hl hu hΓ x
    by_contra hx
    exact ih ι V D hl hu (wmodels_insert hΓ ⟨x, hx⟩)
  | weakAss _ _ ih₁ ih₂ =>
    intro ι _ V D hl hu hΓ
    obtain ⟨x, hx⟩ := ih₁ ι V D hl hu hΓ
    exact ih₂ ι V D hl hu hΓ x hx
  | sr3 _ ih =>
    intro ι _ V D hl hu hΓ x hx
    exact ih ι V D hl hu (wmodels_insert hΓ ⟨x, hx⟩)
  | sr4 _ ih =>
    intro ι _ V D hl hu hΓ
    by_contra hc
    refine ih ι V D hl hu (wmodels_insert hΓ ?_)
    intro x hx
    exact hc ⟨x, hx⟩
  | posDiaI _ ih =>
    intro ι _ V D hl hu hΓ _
    exact hl _ (ih ι V D hl hu hΓ)
  | posDiaE _ ih =>
    intro ι _ V D hl hu hΓ
    exact hu rfl _ (ih ι V D hl hu hΓ (Classical.arbitrary ι))
  | wassDiaI _ ih =>
    intro ι _ V D hl hu hΓ
    exact ⟨Classical.arbitrary ι, hl _ (ih ι V D hl hu hΓ)⟩
  | wassDiaE _ ih =>
    intro ι _ V D hl hu hΓ
    obtain ⟨_, hx⟩ := ih ι V D hl hu hΓ
    exact hu rfl _ hx
  | negNegI _ ih => exact fun ι _ V D hl hu hΓ x hx => hx (ih ι V D hl hu hΓ x)
  | negNegE _ ih =>
    intro ι _ V D hl hu hΓ x
    by_contra hx
    exact ih ι V D hl hu hΓ x hx
  | posNegI _ ih => exact fun ι _ V D hl hu hΓ => ih ι V D hl hu hΓ
  | posNegE _ ih => exact fun ι _ V D hl hu hΓ => ih ι V D hl hu hΓ
  | andI _ _ ih₁ ih₂ =>
    exact fun ι _ V D hl hu hΓ x => ⟨ih₁ ι V D hl hu hΓ x, ih₂ ι V D hl hu hΓ x⟩
  | andE1 _ ih => exact fun ι _ V D hl hu hΓ x => (ih ι V D hl hu hΓ x).1
  | andE2 _ ih => exact fun ι _ V D hl hu hΓ x => (ih ι V D hl hu hΓ x).2

/-- Derivations without `◇`-eliminations are sound for all weak models. -/
theorem soundness_free {Γ : Set (SFormula α)} {c : Concl α} (h : Γ ⊢° c) {ι : Type w}
    [Nonempty ι] (V : ι → Valuation α) (D : Formula α → Prop) (hl : LowerBound D V)
    (hΓ : ∀ ψ ∈ Γ, WSat D V ψ) : WSat D V c :=
  sound_weak h ι V D hl (fun h => nomatch h) hΓ

/-! ### Universal models are weak models -/

section

variable {ι : Type w} (V : ι → Valuation α)

/-- Possibility in a universal model. -/
def poss : Formula α → Prop := fun A => ∃ y, A.uEval V y

theorem wEval_poss (A : Formula α) (x : ι) : A.wEval (poss V) (V x) ↔ A.uEval V x := by
  induction A with
  | atom p => exact Iff.rfl
  | neg A ih => exact not_congr ih
  | and A B ihA ihB => exact and_congr ihA ihB
  | dia A _ => exact Iff.rfl

theorem lowerBound_poss : LowerBound (poss V) V :=
  fun A ⟨x, hx⟩ => ⟨x, (wEval_poss V A x).1 hx⟩

theorem upperBound_poss : UpperBound (poss V) V :=
  fun A ⟨x, hx⟩ => ⟨x, (wEval_poss V A x).2 hx⟩

theorem wsat_poss (c : Concl α) : WSat (poss V) V c ↔ USat V c := by
  cases c with
  | bot => exact Iff.rfl
  | sf φ =>
    obtain ⟨s, A⟩ := φ
    cases s with
    | pos => exact forall_congr' fun x => wEval_poss V A x
    | neg => exact forall_congr' fun x => not_congr (wEval_poss V A x)
    | wrej => exact exists_congr fun x => not_congr (wEval_poss V A x)
    | wass => exact exists_congr fun x => wEval_poss V A x

end

/-- Soundness of EML for universal models. -/
theorem soundness_universal {Γ : Set (SFormula α)} {c : Concl α} (h : Γ ⊢ᵉ c) {ι : Type w}
    [Nonempty ι] (V : ι → Valuation α) (hΓ : ∀ ψ ∈ Γ, USat V ψ) : USat V c :=
  (wsat_poss V c).1 (sound_weak h ι V (poss V) (lowerBound_poss V)
    (fun _ => upperBound_poss V) fun ψ hψ => (wsat_poss V ψ).2 (hΓ ψ hψ))

/-! ### Soundness with respect to S5 -/

/-- **Soundness** (Theorem 4.9.1): if `Γ ⊢EML φ` then `τ[Γ] ⊨S5 τ(φ)`. -/
theorem soundness {Γ : Set (SFormula α)} {φ : SFormula α} (h : Γ ⊢ᵉ φ) :
    tr '' Γ ⊨ˢ tr φ := by
  intro M x hΓ
  have : Nonempty {y // M.rel x y} := ⟨⟨x, M.equiv.refl x⟩⟩
  rw [sat_tr_iff]
  refine soundness_universal h (M.cluster x) fun ψ hψ => ?_
  exact (sat_tr_iff M x ψ).1 (hΓ _ ⟨ψ, hψ, rfl⟩)

/-- Soundness for absurdity: if `Γ ⊢EML ⊥` then `τ[Γ]` is not S5-satisfiable. -/
theorem soundness_bot {Γ : Set (SFormula α)} (h : Γ ⊢ᵉ .bot) (M : S5Model α)
    (x : M.World) : ¬ ∀ ψ ∈ Γ, M.Sat (tr ψ) x := by
  intro hΓ
  have : Nonempty {y // M.rel x y} := ⟨⟨x, M.equiv.refl x⟩⟩
  exact soundness_universal h (M.cluster x) fun ψ hψ => (sat_tr_iff M x ψ).1 (hΓ ψ hψ)

end Multilateral.EML
