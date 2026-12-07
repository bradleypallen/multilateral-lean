/-
Basic Multilateral Logic (BML): soundness.

Source: *Reasoning with Attitude*, Theorem 3.8.2, p. 94. (The statement printed there has
`⊨` and `⊢` the wrong way round; the proof is of the direction proved here.)
-/
import Multilateral.BML.Calculus
import Multilateral.BML.Semantics

namespace Multilateral.BML

universe u

variable {α : Type u}

open Formula PointedModel

/-- **Soundness** (Theorem 3.8.2): what is derivable holds in every ω-pointed model of the
premisses. -/
theorem soundness {Γ : Set (SFormula α)} {c : Concl α} (h : Γ ⊢ᵇ c) : Γ ⊨ᵇ c := by
  induction h with
  | ax hφ => exact fun V hV => hV _ hφ
  | weakRej _ _ ih₁ ih₂ =>
    intro V hV
    obtain ⟨x, hx⟩ := ih₂ V hV
    exact hx (ih₁ V hV x)
  | sr1 _ ih =>
    intro V hV
    by_contra hc
    refine ih V (hV.insert ?_)
    intro x
    by_contra hx
    exact hc ⟨x, hx⟩
  | sr2 _ ih =>
    intro V hV x
    by_contra hx
    exact ih V (hV.insert ⟨x, hx⟩)
  | strongRej _ _ ih₁ ih₂ =>
    intro V hV
    exact ih₂ V hV 0 (ih₁ V hV 0)
  | sr1s hΔ hs _ ih =>
    -- Collapse the model onto a point where `A` is true.
    intro V hV x hx
    exact ih (const (V x)) (((hV.mono hΔ).collapse hs x).insert (fun _ => hx))
  | sr2s hΔ hs _ ih =>
    -- Collapse the model onto a point where `A` is false.
    intro V hV x
    by_contra hx
    exact ih (const (V x)) (((hV.mono hΔ).collapse hs x).insert (fun _ => hx))
  | posNegI _ ih => exact fun V hV => ih V hV
  | posNegE _ ih => exact fun V hV => ih V hV
  | negNegI _ ih => exact fun V hV x hx => hx (ih V hV x)
  | negNegE _ ih =>
    intro V hV x
    by_contra hx
    exact ih V hV x hx
  | andI _ _ ih₁ ih₂ => exact fun V hV x => ⟨ih₁ V hV x, ih₂ V hV x⟩
  | andE1 _ ih => exact fun V hV x => (ih V hV x).1
  | andE2 _ ih => exact fun V hV x => (ih V hV x).2

/-- A set of signed sentences with an ω-pointed model is consistent. -/
theorem consistent_of_models {Γ : Set (SFormula α)} {V : PointedModel α} (hV : V.Models Γ) :
    Consistent Γ :=
  fun h => soundness h V hV

end Multilateral.BML
