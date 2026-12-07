/-
Probabilistic Epistemic Multilateral Logic (PEML): syntax.

Source: L. Incurvati and J. J. Schlöder, *Reasoning with Attitude* (OUP 2023), Chapter 9.
-/
import Mathlib

namespace Multilateral.PEML

universe u

/-- Sentences: the language of EML with `▵` ("it is probable that", written `△` here) and
the comparative `A ▵≥ B` ("`A` is at least as probable as `B`", written `A ⊵ B`). -/
inductive Formula (α : Type u) : Type u
  /-- A propositional atom. -/
  | atom : α → Formula α
  /-- Negation `¬A`. -/
  | neg : Formula α → Formula α
  /-- Conjunction `A ∧ B`. -/
  | and : Formula α → Formula α → Formula α
  /-- Epistemic possibility `◇A`. -/
  | dia : Formula α → Formula α
  /-- `▵A`: it is probable that `A`. -/
  | prob : Formula α → Formula α
  /-- `A ▵≥ B`: `A` is at least as probable as `B` (§9.8). -/
  | geq : Formula α → Formula α → Formula α

namespace Formula

variable {α : Type u}

/-- `A ∨ B` abbreviates `¬(¬A ∧ ¬B)`. -/
def or (A B : Formula α) : Formula α := neg (and (neg A) (neg B))

/-- The material conditional `A ⊃ B`, written `A ⇒ B` here, abbreviates `¬(A ∧ ¬B)`. -/
def imp (A B : Formula α) : Formula α := neg (and A (neg B))

/-- Epistemic necessity `□A` abbreviates `¬◇¬A`. -/
def box (A : Formula α) : Formula α := neg (dia (neg A))

@[inherit_doc] scoped prefix:max "∼" => Formula.neg
@[inherit_doc] scoped infixl:69 " ⋏ " => Formula.and
@[inherit_doc] scoped infixl:68 " ⋎ " => Formula.or
@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.imp
@[inherit_doc] scoped prefix:max "◇" => Formula.dia
@[inherit_doc] scoped prefix:max "□" => Formula.box
@[inherit_doc] scoped prefix:max "△" => Formula.prob
@[inherit_doc] scoped infix:65 " ⊵ " => Formula.geq

end Formula

/-- The six unary force markers: strong, weak and moderate assertion and rejection. -/
inductive Sign : Type
  /-- Strong assertion `+`. -/
  | pos
  /-- Strong rejection `−`. -/
  | neg
  /-- Weak rejection `⊖`. -/
  | wrej
  /-- Weak assertion `⊕`. -/
  | wass
  /-- Moderate assertion, realized by "probably". -/
  | mass
  /-- Moderate rejection. -/
  | mrej
  deriving DecidableEq

/-- An attitude expression: a signed sentence or a comparative speech act. -/
inductive Item (α : Type u) : Type u
  /-- A sentence under a unary force marker. -/
  | sf : Sign → Formula α → Item α
  /-- The comparative speech act `≾(A, B)`: "`A` no more probably than `B`" (p. 294). -/
  | cmp : Formula α → Formula α → Item α

/-- The items that may be premisses of a starred subderivation: strongly asserted and
strongly rejected sentences (p. 289). -/
def Item.Strong {α : Type u} : Item α → Prop
  | .sf .pos _ => True
  | .sf .neg _ => True
  | _ => False

/-- Strong assertion `+A`. -/
scoped notation:55 "⊹" A:56 => Item.sf Sign.pos A
/-- Strong rejection `−A`. -/
scoped notation:55 "⊟" A:56 => Item.sf Sign.neg A
/-- Weak rejection `⊖A`. -/
scoped notation:55 "⊖" A:56 => Item.sf Sign.wrej A
/-- Weak assertion `⊕A`. -/
scoped notation:55 "⊕" A:56 => Item.sf Sign.wass A
/-- Moderate assertion of `A`. -/
scoped notation:55 "⊞" A:56 => Item.sf Sign.mass A
/-- Moderate rejection of `A`. (The book writes a boxed minus, used here for strong
rejection.) -/
scoped notation:55 "⊠" A:56 => Item.sf Sign.mrej A

/-- What can stand at the root of a derivation: an attitude expression or absurdity. -/
inductive Concl (α : Type u) : Type u
  | bot : Concl α
  | it : Item α → Concl α

instance {α : Type u} : Coe (Item α) (Concl α) := ⟨Concl.it⟩

/-- A set of attitude expressions all of which are strong. -/
def StrongSet {α : Type u} (Γ : Set (Item α)) : Prop := ∀ φ ∈ Γ, φ.Strong

namespace StrongSet

variable {α : Type u} {Γ Δ : Set (Item α)}

theorem mono (h : StrongSet Γ) (hΔ : Δ ⊆ Γ) : StrongSet Δ := fun φ hφ => h φ (hΔ hφ)

theorem insert {φ : Item α} (h : StrongSet Γ) (hφ : φ.Strong) : StrongSet (insert φ Γ) := by
  rintro ψ (rfl | hψ)
  · exact hφ
  · exact h ψ hψ

theorem singleton {φ : Item α} (hφ : φ.Strong) : StrongSet {φ} := by
  rintro ψ rfl
  exact hφ

end StrongSet

end Multilateral.PEML
