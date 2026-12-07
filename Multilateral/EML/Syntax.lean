/-
Epistemic Multilateral Logic (EML): syntax.

Source: L. Incurvati and J. J. Schlöder, *Reasoning with Attitude* (OUP 2023), §4.4–4.6.
-/
import Mathlib

namespace Multilateral.EML

universe u

/-- Sentences of the language `ℒ◇` over atoms `α`: `¬`, `∧` and the epistemic modal `◇`
("might") are primitive (p. 108). -/
inductive Formula (α : Type u) : Type u
  /-- A propositional atom. -/
  | atom : α → Formula α
  /-- Negation `¬A`. -/
  | neg : Formula α → Formula α
  /-- Conjunction `A ∧ B`. -/
  | and : Formula α → Formula α → Formula α
  /-- Epistemic possibility `◇A`, "it might be that `A`". -/
  | dia : Formula α → Formula α
  deriving DecidableEq

namespace Formula

variable {α : Type u}

/-- `A ∨ B` abbreviates `¬(¬A ∧ ¬B)`. -/
def or (A B : Formula α) : Formula α := neg (and (neg A) (neg B))

/-- The material conditional `A ⊃ B`, written `A ⇒ B` here, abbreviates `¬(A ∧ ¬B)`. -/
def imp (A B : Formula α) : Formula α := neg (and A (neg B))

/-- Epistemic necessity `□A` ("must") abbreviates `¬◇¬A` (p. 119). -/
def box (A : Formula α) : Formula α := neg (dia (neg A))

@[inherit_doc] scoped prefix:max "∼" => Formula.neg
@[inherit_doc] scoped infixl:69 " ⋏ " => Formula.and
@[inherit_doc] scoped infixl:68 " ⋎ " => Formula.or
@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.imp
@[inherit_doc] scoped prefix:max "◇" => Formula.dia
@[inherit_doc] scoped prefix:max "□" => Formula.box

end Formula

/-- The four force markers of EML: strong assertion `+`, strong rejection `−`, weak
rejection `⊖` and weak assertion `⊕`. -/
inductive Sign : Type
  | pos
  | neg
  | wrej
  | wass
  deriving DecidableEq

/-- The strong force markers are `+` and `−`. -/
def Sign.IsStrong : Sign → Prop
  | .pos => True
  | .neg => True
  | .wrej => False
  | .wass => False

/-- A signed sentence. -/
structure SFormula (α : Type u) : Type u where
  sign : Sign
  formula : Formula α
  deriving DecidableEq

namespace SFormula

variable {α : Type u}

/-- A signed sentence is *strong* if it is strongly asserted or strongly rejected. Only
strong sentences may occur as premisses of an evidence-preserving derivation. -/
def Strong (φ : SFormula α) : Prop := φ.sign.IsStrong

@[simp] theorem strong_pos (A : Formula α) : Strong ⟨.pos, A⟩ := trivial
@[simp] theorem strong_neg (A : Formula α) : Strong ⟨.neg, A⟩ := trivial
@[simp] theorem not_strong_wrej (A : Formula α) : ¬ Strong ⟨.wrej, A⟩ := id
@[simp] theorem not_strong_wass (A : Formula α) : ¬ Strong ⟨.wass, A⟩ := id

end SFormula

/-- Strong assertion `+A`. -/
scoped notation:55 "⊹" A:56 => SFormula.mk Sign.pos A
/-- Strong rejection `−A`. -/
scoped notation:55 "⊟" A:56 => SFormula.mk Sign.neg A
/-- Weak rejection `⊖A`. -/
scoped notation:55 "⊖" A:56 => SFormula.mk Sign.wrej A
/-- Weak assertion `⊕A`. -/
scoped notation:55 "⊕" A:56 => SFormula.mk Sign.wass A

/-- What can stand at the root of a derivation: a signed sentence or absurdity `⊥`. -/
inductive Concl (α : Type u) : Type u
  | bot : Concl α
  | sf : SFormula α → Concl α

instance {α : Type u} : Coe (SFormula α) (Concl α) := ⟨Concl.sf⟩

/-- A set of signed sentences is strong if all its members are. -/
def StrongSet {α : Type u} (Γ : Set (SFormula α)) : Prop := ∀ φ ∈ Γ, φ.Strong

namespace StrongSet

variable {α : Type u} {Γ Δ : Set (SFormula α)}

theorem mono (h : StrongSet Γ) (hΔ : Δ ⊆ Γ) : StrongSet Δ := fun φ hφ => h φ (hΔ hφ)

theorem insert {φ : SFormula α} (h : StrongSet Γ) (hφ : φ.Strong) :
    StrongSet (insert φ Γ) := by
  rintro ψ (rfl | hψ)
  · exact hφ
  · exact h ψ hψ

theorem empty : StrongSet (∅ : Set (SFormula α)) := fun _ h => absurd h (Set.notMem_empty _)

end StrongSet

end Multilateral.EML
