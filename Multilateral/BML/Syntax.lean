/-
Basic Multilateral Logic (BML): syntax.

Source: L. Incurvati and J. J. Schlöder, *Reasoning with Attitude* (OUP 2023),
§3.6 and Appendix 3.8.
-/
import Mathlib

namespace Multilateral.BML

universe u

/-- Sentences of propositional logic over atoms `α`. As in the book (p. 89), `¬` and `∧`
are primitive; `∨` and `⊃` are abbreviations. -/
inductive Formula (α : Type u) : Type u
  /-- A propositional atom. -/
  | atom : α → Formula α
  /-- Negation `¬A`. -/
  | neg : Formula α → Formula α
  /-- Conjunction `A ∧ B`. -/
  | and : Formula α → Formula α → Formula α
  deriving DecidableEq

deriving instance Countable for Formula

namespace Formula

variable {α : Type u}

/-- `A ∨ B` abbreviates `¬(¬A ∧ ¬B)`. -/
def or (A B : Formula α) : Formula α := neg (and (neg A) (neg B))

/-- The material conditional `A ⊃ B`, written `A ⇒ B` here, abbreviates `¬(A ∧ ¬B)`. -/
def imp (A B : Formula α) : Formula α := neg (and A (neg B))

@[inherit_doc] scoped prefix:max "∼" => Formula.neg
@[inherit_doc] scoped infixl:69 " ⋏ " => Formula.and
@[inherit_doc] scoped infixl:68 " ⋎ " => Formula.or
@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.imp

end Formula

/-- The three force markers of BML: strong assertion `+`, strong rejection `−`
and weak rejection `⊖`. -/
inductive Sign : Type
  | pos
  | neg
  | wrej
  deriving DecidableEq

/-- A signed sentence. -/
structure SFormula (α : Type u) : Type u where
  sign : Sign
  formula : Formula α
  deriving DecidableEq

namespace SFormula

variable {α : Type u}

/-- A signed sentence is *strong* if it is not weakly rejected. Strong sentences are the
ones that may occur as premisses of an evidence-preserving (starred) derivation. -/
def Strong (φ : SFormula α) : Prop := φ.sign ≠ Sign.wrej

@[simp] theorem strong_pos (A : Formula α) : Strong ⟨.pos, A⟩ := by simp [Strong]
@[simp] theorem strong_neg (A : Formula α) : Strong ⟨.neg, A⟩ := by simp [Strong]
@[simp] theorem not_strong_wrej (A : Formula α) : ¬ Strong ⟨.wrej, A⟩ := by simp [Strong]

end SFormula

/-- Strong assertion `+A`. -/
scoped notation:55 "⊹" A:56 => SFormula.mk Sign.pos A
/-- Strong rejection `−A`. -/
scoped notation:55 "⊟" A:56 => SFormula.mk Sign.neg A
/-- Weak rejection `⊖A`. -/
scoped notation:55 "⊖" A:56 => SFormula.mk Sign.wrej A

/-- What can stand at the root of a derivation: a signed sentence or absurdity `⊥`.
Absurdity is a punctuation mark, not a sentence, so it carries no sign. -/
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

end Multilateral.BML
