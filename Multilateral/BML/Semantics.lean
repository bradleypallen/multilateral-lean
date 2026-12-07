/-
Basic Multilateral Logic (BML): model theory.

Source: *Reasoning with Attitude*, Appendix 3.8, p. 94.
-/
import Multilateral.BML.Syntax

namespace Multilateral.BML

universe u

variable {α : Type u}

open Formula

/-- A model of classical propositional logic: a valuation of the atoms. -/
abbrev Valuation (α : Type u) : Type u := α → Prop

namespace Formula

/-- Truth of a sentence in a classical valuation. -/
def eval (v : Valuation α) : Formula α → Prop
  | atom p => v p
  | neg A => ¬ eval v A
  | and A B => eval v A ∧ eval v B

@[simp] theorem eval_atom (v : Valuation α) (p : α) : (atom p).eval v ↔ v p := Iff.rfl
@[simp] theorem eval_neg (v : Valuation α) (A : Formula α) : (∼A).eval v ↔ ¬ A.eval v := Iff.rfl
@[simp] theorem eval_and (v : Valuation α) (A B : Formula α) :
    (A ⋏ B).eval v ↔ A.eval v ∧ B.eval v := Iff.rfl

@[simp] theorem eval_or (v : Valuation α) (A B : Formula α) :
    (A ⋎ B).eval v ↔ A.eval v ∨ B.eval v := by
  simp only [Formula.or, eval_neg, eval_and]
  tauto

@[simp] theorem eval_imp (v : Valuation α) (A B : Formula α) :
    (A ⇒ B).eval v ↔ (A.eval v → B.eval v) := by
  simp only [Formula.imp, eval_neg, eval_and]
  tauto

end Formula

/-- Classical consequence `Γ ⊨CPL A`. -/
def CPLEntails (Γ : Set (Formula α)) (A : Formula α) : Prop :=
  ∀ v : Valuation α, (∀ B ∈ Γ, B.eval v) → A.eval v

@[inherit_doc] scoped infix:50 " ⊨ᶜ " => CPLEntails

/-- An ω-pointed model: a classical valuation at each point of `ω`. -/
abbrev PointedModel (α : Type u) : Type u := ℕ → Valuation α

namespace PointedModel

variable (V : PointedModel α)

/-- Satisfaction in an ω-pointed model. Force markers are read globally: `+A` holds if `A`
is true at every point, `−A` if `A` is false at every point, and `⊖A` if `A` is false at
some point. Absurdity never holds. -/
def Sat : Concl α → Prop
  | .bot => False
  | .sf ⟨.pos, A⟩ => ∀ x, A.eval (V x)
  | .sf ⟨.neg, A⟩ => ∀ x, ¬ A.eval (V x)
  | .sf ⟨.wrej, A⟩ => ∃ x, ¬ A.eval (V x)

@[simp] theorem sat_bot : ¬ V.Sat .bot := id
@[simp] theorem sat_pos (A : Formula α) : V.Sat (⊹A) ↔ ∀ x, A.eval (V x) := Iff.rfl
@[simp] theorem sat_neg (A : Formula α) : V.Sat (⊟A) ↔ ∀ x, ¬ A.eval (V x) := Iff.rfl
@[simp] theorem sat_wrej (A : Formula α) : V.Sat (⊖A) ↔ ∃ x, ¬ A.eval (V x) := Iff.rfl

/-- `V` is a model of a set of signed sentences. -/
def Models (Γ : Set (SFormula α)) : Prop := ∀ ψ ∈ Γ, V.Sat ψ

variable {V}

theorem Models.insert {Γ : Set (SFormula α)} {φ : SFormula α} (hΓ : V.Models Γ)
    (hφ : V.Sat φ) : V.Models (insert φ Γ) := by
  rintro ψ (rfl | hψ)
  · exact hφ
  · exact hΓ ψ hψ

theorem Models.mono {Γ Δ : Set (SFormula α)} (hΓ : V.Models Γ) (h : Δ ⊆ Γ) : V.Models Δ :=
  fun ψ hψ => hΓ ψ (h hψ)

/-- The model all of whose points are the valuation `v`. -/
def const (v : Valuation α) : PointedModel α := fun _ => v

/-- Strong sentences persist when a model is collapsed onto one of its points. This is
the fact behind the soundness of Smileian reductio* (p. 94). -/
theorem Models.collapse {Δ : Set (SFormula α)} (hs : StrongSet Δ) (hΔ : V.Models Δ) (x : ℕ) :
    (const (V x)).Models Δ := by
  rintro ⟨s, A⟩ hψ
  cases s with
  | pos => exact fun _ => hΔ _ hψ x
  | neg => exact fun _ => hΔ _ hψ x
  | wrej => exact absurd (hs _ hψ) (SFormula.not_strong_wrej A)

end PointedModel

/-- Consequence over ω-pointed models, `Γ ⊨BML c`. -/
def Entails (Γ : Set (SFormula α)) (c : Concl α) : Prop :=
  ∀ V : PointedModel α, V.Models Γ → V.Sat c

@[inherit_doc] scoped infix:50 " ⊨ᵇ " => Entails

end Multilateral.BML
