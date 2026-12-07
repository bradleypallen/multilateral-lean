/-
Multilateral logic with a truth predicate: syntax.

Source: L. Incurvati and J. J. Schlöder, *Reasoning with Attitude* (OUP 2023), Chapter 7.

One language serves the whole chapter. Besides the truth predicate it has the
paradoxicality predicate of §7.6, the strong assertibility predicate and the primitive
weak rejectability predicate of §7.7, and the modal `◇` needed for the Epistemic Liars of
§7.8.
-/
import Mathlib

namespace Multilateral.Truth

universe u

/-- The predicates of sentences used in Chapter 7. -/
inductive Pred : Type
  /-- Truth, `Tr`. -/
  | tr
  /-- Paradoxicality, `Par` (§7.6). -/
  | par
  /-- Strong assertibility, `StA` (§7.7). -/
  | sta
  /-- Weak rejectability as a primitive predicate, `WRej` (§7.7, after Murzi and
  Carrara). -/
  | wrej
  deriving DecidableEq

/-- Sentences. `quote k A` applies the predicate `k` to a name of the sentence `A`. -/
inductive Formula (α : Type u) : Type u
  /-- A propositional atom. -/
  | atom : α → Formula α
  /-- Negation `¬A`. -/
  | neg : Formula α → Formula α
  /-- Conjunction `A ∧ B`. -/
  | and : Formula α → Formula α → Formula α
  /-- Epistemic possibility `◇A`. -/
  | dia : Formula α → Formula α
  /-- A predicate applied to the name `⌜A⌝` of a sentence. -/
  | quote : Pred → Formula α → Formula α

namespace Formula

variable {α : Type u}

/-- `A ∨ B` abbreviates `¬(¬A ∧ ¬B)`. -/
def or (A B : Formula α) : Formula α := neg (and (neg A) (neg B))

/-- The material conditional `A ⊃ B`, written `A ⇒ B` here, abbreviates `¬(A ∧ ¬B)`. -/
def imp (A B : Formula α) : Formula α := neg (and A (neg B))

/-- Material equivalence `A ⊂⊃ B`, written `A ⇔ B` here. -/
def iff (A B : Formula α) : Formula α := and (imp A B) (imp B A)

/-- Epistemic necessity `□A` abbreviates `¬◇¬A`. -/
def box (A : Formula α) : Formula α := neg (dia (neg A))

@[inherit_doc] scoped prefix:max "∼" => Formula.neg
@[inherit_doc] scoped infixl:69 " ⋏ " => Formula.and
@[inherit_doc] scoped infixl:68 " ⋎ " => Formula.or
@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.imp
@[inherit_doc] scoped infix:55 " ⇔ " => Formula.iff
@[inherit_doc] scoped prefix:max "◇" => Formula.dia
@[inherit_doc] scoped prefix:max "□" => Formula.box

/-- `Tr⌜A⌝`: `A` is true. -/
scoped notation "Tr⌜" A "⌝" => Formula.quote Pred.tr A
/-- `Par⌜A⌝`: `A` is paradoxical. -/
scoped notation "Par⌜" A "⌝" => Formula.quote Pred.par A
/-- `StA⌜A⌝`: `A` is strongly assertible. -/
scoped notation "StA⌜" A "⌝" => Formula.quote Pred.sta A
/-- `WRej⌜A⌝`: `A` is weakly rejectable (primitive predicate). -/
scoped notation "WRej⌜" A "⌝" => Formula.quote Pred.wrej A

end Formula

/-- The four force markers: strong assertion `+`, strong rejection `−`, weak rejection `⊖`
and weak assertion `⊕`. -/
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

namespace SFormula

variable {α : Type u}

/-- A signed sentence is *strong* if it is strongly asserted or strongly rejected. -/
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

theorem singleton {φ : SFormula α} (hφ : φ.Strong) : StrongSet {φ} := by
  rintro ψ rfl
  exact hφ

end StrongSet

end Multilateral.Truth
