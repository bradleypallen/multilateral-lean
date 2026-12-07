/-
Epistemic Multilateral Logic (EML): S5 semantics and the translation `τ`.

Source: *Reasoning with Attitude*, Appendix 4.9, p. 134.
-/
import Multilateral.EML.Syntax

namespace Multilateral.EML

universe u w

variable {α : Type u}

open Formula

/-- A valuation of the atoms. -/
abbrev Valuation (α : Type u) : Type u := α → Prop

/-! ### Universal models

An S5 model in which every world sees every world. Signed sentences are evaluated in such
a model as a whole, as in the ω-pointed models of BML. -/

namespace Formula

/-- Truth at a point of a universal model: `◇A` is true if `A` is true at some point. -/
def uEval {ι : Type w} (V : ι → Valuation α) : Formula α → ι → Prop
  | atom p, x => V x p
  | neg A, x => ¬ uEval V A x
  | and A B, x => uEval V A x ∧ uEval V B x
  | dia A, _ => ∃ y, uEval V A y

end Formula

/-- Satisfaction of a signed sentence in a universal model: `+A` if `A` is true everywhere,
`−A` if false everywhere, `⊖A` if false somewhere, `⊕A` if true somewhere. -/
def USat {ι : Type w} (V : ι → Valuation α) : Concl α → Prop
  | .bot => False
  | .sf ⟨.pos, A⟩ => ∀ x, A.uEval V x
  | .sf ⟨.neg, A⟩ => ∀ x, ¬ A.uEval V x
  | .sf ⟨.wrej, A⟩ => ∃ x, ¬ A.uEval V x
  | .sf ⟨.wass, A⟩ => ∃ x, A.uEval V x

/-! ### Kripke models for S5 -/

/-- A Kripke model whose accessibility relation is an equivalence. -/
structure S5Model (α : Type u) : Type (u + 1) where
  /-- The worlds. -/
  World : Type u
  /-- Accessibility. -/
  rel : World → World → Prop
  /-- Accessibility is an equivalence relation. -/
  equiv : Equivalence rel
  /-- The valuation at each world. -/
  val : World → Valuation α

namespace S5Model

variable (M : S5Model α)

/-- Truth at a world. -/
def Sat : Formula α → M.World → Prop
  | .atom p, x => M.val x p
  | .neg A, x => ¬ Sat A x
  | .and A B, x => Sat A x ∧ Sat B x
  | .dia A, x => ∃ y, M.rel x y ∧ Sat A y

theorem sat_box (A : Formula α) (x : M.World) :
    M.Sat (□A) x ↔ ∀ y, M.rel x y → M.Sat A y := by
  simp only [Formula.box, Sat]
  constructor
  · intro h y hy
    by_contra hA
    exact h ⟨y, hy, hA⟩
  · rintro h ⟨y, hy, hA⟩
    exact hA (h y hy)

end S5Model

/-- Local S5 consequence: `Γ ⊨S5 A`. -/
def S5Entails (Γ : Set (Formula α)) (A : Formula α) : Prop :=
  ∀ (M : S5Model α) (x : M.World), (∀ B ∈ Γ, M.Sat B x) → M.Sat A x

@[inherit_doc] scoped infix:50 " ⊨ˢ " => S5Entails

/-- The translation `τ` of signed sentences into `ℒ◇` (p. 134). -/
def tr : SFormula α → Formula α
  | ⟨.pos, A⟩ => □A
  | ⟨.neg, A⟩ => □∼A
  | ⟨.wrej, A⟩ => ∼□A
  | ⟨.wass, A⟩ => ∼□∼A

/-! ### From Kripke models to universal models -/

/-- The worlds accessible from `x`, as a universal model. -/
def S5Model.cluster (M : S5Model α) (x : M.World) : {y // M.rel x y} → Valuation α :=
  fun y => M.val y.1

theorem uEval_cluster (M : S5Model α) (x : M.World) (A : Formula α)
    (y : {y // M.rel x y}) : A.uEval (M.cluster x) y ↔ M.Sat A y.1 := by
  induction A generalizing y with
  | atom p => exact Iff.rfl
  | neg A ih => exact not_congr (ih y)
  | and A B ihA ihB => exact and_congr (ihA y) (ihB y)
  | dia A ih =>
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z.1, M.equiv.trans (M.equiv.symm y.2) z.2, (ih z).1 hz⟩
    · rintro ⟨z, hz, hA⟩
      exact ⟨⟨z, M.equiv.trans y.2 hz⟩, (ih _).2 hA⟩

/-- The translation of a signed sentence is true at a world just in case the signed
sentence is satisfied by the universal model of the worlds accessible from it. -/
theorem sat_tr_iff (M : S5Model α) (x : M.World) (φ : SFormula α) :
    M.Sat (tr φ) x ↔ USat (M.cluster x) φ := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos =>
    show M.Sat (□A) x ↔ ∀ y, A.uEval (M.cluster x) y
    rw [M.sat_box]
    exact ⟨fun h y => (uEval_cluster M x A y).2 (h y.1 y.2),
      fun h y hy => (uEval_cluster M x A ⟨y, hy⟩).1 (h ⟨y, hy⟩)⟩
  | neg =>
    show M.Sat (□∼A) x ↔ ∀ y, ¬ A.uEval (M.cluster x) y
    rw [M.sat_box]
    exact ⟨fun h y hA => h y.1 y.2 ((uEval_cluster M x A y).1 hA),
      fun h y hy hA => h ⟨y, hy⟩ ((uEval_cluster M x A ⟨y, hy⟩).2 hA)⟩
  | wrej =>
    show ¬ M.Sat (□A) x ↔ ∃ y, ¬ A.uEval (M.cluster x) y
    rw [M.sat_box]
    constructor
    · intro h
      by_contra hc
      refine h fun y hy => ?_
      by_contra hA
      exact hc ⟨⟨y, hy⟩, fun hu => hA ((uEval_cluster M x A ⟨y, hy⟩).1 hu)⟩
    · rintro ⟨y, hy⟩ h
      exact hy ((uEval_cluster M x A y).2 (h y.1 y.2))
  | wass =>
    show ¬ M.Sat (□∼A) x ↔ ∃ y, A.uEval (M.cluster x) y
    rw [M.sat_box]
    constructor
    · intro h
      by_contra hc
      exact h fun y hy hA => hc ⟨⟨y, hy⟩, (uEval_cluster M x A ⟨y, hy⟩).2 hA⟩
    · rintro ⟨y, hy⟩ h
      exact h y.1 y.2 ((uEval_cluster M x A y).1 hy)

end Multilateral.EML
