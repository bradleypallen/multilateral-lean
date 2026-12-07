/-
Multilateral logic with conditionals: syntax.

Source: L. Incurvati and J. J. Schlöder, *Reasoning with Attitude* (OUP 2023), Chapter 8.
-/
import Mathlib

namespace Multilateral.Cond

universe u

/-- The two moods of conditionals and of supposition: indicative and subjunctive. -/
inductive Mood : Type
  | ind
  | subj
  deriving DecidableEq

/-- Sentences: the language of EML with an embeddable conditional in each mood. -/
inductive Formula (α : Type u) : Type u
  /-- A propositional atom. -/
  | atom : α → Formula α
  /-- Negation `¬A`. -/
  | neg : Formula α → Formula α
  /-- Conjunction `A ∧ B`. -/
  | and : Formula α → Formula α → Formula α
  /-- Epistemic possibility `◇A`. -/
  | dia : Formula α → Formula α
  /-- The embeddable conditional: `A → B` (indicative) or `A □→ B` (subjunctive). -/
  | cond : Mood → Formula α → Formula α → Formula α

namespace Formula

variable {α : Type u}

/-- `A ∨ B` abbreviates `¬(¬A ∧ ¬B)`. -/
def or (A B : Formula α) : Formula α := neg (and (neg A) (neg B))

/-- The material conditional `A ⊃ B`, written `A ⇒ B` here, abbreviates `¬(A ∧ ¬B)`. -/
def imp (A B : Formula α) : Formula α := neg (and A (neg B))

/-- Epistemic necessity `□A` abbreviates `¬◇¬A`. -/
def box (A : Formula α) : Formula α := neg (dia (neg A))

/-- A sentence is *factual* if it is a Boolean combination of atoms (p. 245). -/
def Boolean : Formula α → Prop
  | atom _ => True
  | neg A => A.Boolean
  | and A B => A.Boolean ∧ B.Boolean
  | dia _ => False
  | cond _ _ _ => False

@[inherit_doc] scoped prefix:max "∼" => Formula.neg
@[inherit_doc] scoped infixl:69 " ⋏ " => Formula.and
@[inherit_doc] scoped infixl:68 " ⋎ " => Formula.or
@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.imp
@[inherit_doc] scoped prefix:max "◇" => Formula.dia
@[inherit_doc] scoped prefix:max "□" => Formula.box

end Formula

/-- The four unary force markers of EML. -/
inductive Sign : Type
  | pos
  | neg
  | wrej
  | wass
  deriving DecidableEq

/-- An attitude expression: a signed sentence, a supposition, or a conditional speech
act. -/
inductive Item (α : Type u) : Type u
  /-- A sentence under one of the unary force markers `+`, `−`, `⊖`, `⊕`. -/
  | sf : Sign → Formula α → Item α
  /-- Supposition: `𝕊ᴵA` (indicative) or `𝕊□A` (subjunctive). -/
  | sup : Mood → Formula α → Item α
  /-- A conditional speech act with a binary force marker: `⇒₊(A, B)`, `⇒₋(A, B)`,
  `⇒⊕(A, B)`, `⇒⊖(A, B)`, or the subjunctive `□⇒` analogues. -/
  | ca : Mood → Sign → Formula α → Formula α → Item α

namespace Item

variable {α : Type u}

/-- The items that may be premisses of a starred subderivation: strongly signed sentences
and conditional speech acts. (The derivation on p. 232 applies Smileian reductio* with a
conditional assertion among the premisses.) -/
def Strong : Item α → Prop
  | sf .pos _ => True
  | sf .neg _ => True
  | sf .wrej _ => False
  | sf .wass _ => False
  | sup _ _ => False
  | ca _ _ _ _ => True

/-- The conditional speech acts. -/
def IsCa : Item α → Prop
  | ca _ _ _ _ => True
  | _ => False

end Item

/-- Strong assertion `+A`. -/
scoped notation:55 "⊹" A:56 => Item.sf Sign.pos A
/-- Strong rejection `−A`. -/
scoped notation:55 "⊟" A:56 => Item.sf Sign.neg A
/-- Weak rejection `⊖A`. -/
scoped notation:55 "⊖" A:56 => Item.sf Sign.wrej A
/-- Weak assertion `⊕A`. -/
scoped notation:55 "⊕" A:56 => Item.sf Sign.wass A

/-- What can stand at the root of a derivation: an attitude expression or absurdity. -/
inductive Concl (α : Type u) : Type u
  | bot : Concl α
  | it : Item α → Concl α

instance {α : Type u} : Coe (Item α) (Concl α) := ⟨Concl.it⟩

/-- A set of attitude expressions all of which may be premisses of a starred
subderivation. -/
def StrongSet {α : Type u} (Γ : Set (Item α)) : Prop := ∀ φ ∈ Γ, φ.Strong

theorem StrongSet.insert {α : Type u} {Γ : Set (Item α)} {φ : Item α} (h : StrongSet Γ)
    (hφ : φ.Strong) : StrongSet (insert φ Γ) := by
  rintro ψ (rfl | hψ)
  · exact hφ
  · exact h ψ hψ

end Multilateral.Cond
