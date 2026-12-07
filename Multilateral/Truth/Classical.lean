/-
Multilateral logic with a truth predicate: classical reasoning under assertion.

Every derivation in Basic Multilateral Logic carries over to every calculus of this
family, under any substitution of sentences for atoms and in starred subderivations too.
With Theorem 3.6.1 this makes all classically valid arguments available, which is the
left-to-right half of Theorem 7.4.1 (p. 206) and what the book's derivations rely on when
they leave "classically valid transformations" unlabelled (p. 212).
-/
import Multilateral.Truth.Calculus
import Multilateral.BML.Classicality

namespace Multilateral.Truth

universe u

variable {α γ : Type u}

open Formula

/-- `σ[A]`: substitute sentences for the atoms of a propositional formula. -/
def ofBML (σ : γ → Formula α) : BML.Formula γ → Formula α
  | .atom p => σ p
  | .neg A => ∼(ofBML σ A)
  | .and A B => ofBML σ A ⋏ ofBML σ B

/-- The force markers of BML among those used here. -/
def ofBMLSign : BML.Sign → Sign
  | .pos => .pos
  | .neg => .neg
  | .wrej => .wrej

/-- Substitution on signed sentences. -/
def ofBMLS (σ : γ → Formula α) (φ : BML.SFormula γ) : SFormula α :=
  ⟨ofBMLSign φ.sign, ofBML σ φ.formula⟩

/-- Substitution on conclusions. -/
def ofBMLC (σ : γ → Formula α) : BML.Concl γ → Concl α
  | .bot => .bot
  | .sf φ => .sf (ofBMLS σ φ)

private theorem strongSet_image (σ : γ → Formula α) {Δ : Set (BML.SFormula γ)}
    (hs : BML.StrongSet Δ) : StrongSet (ofBMLS σ '' Δ) := by
  rintro _ ⟨⟨sg, A⟩, hφ, rfl⟩
  have h := hs _ hφ
  cases sg with
  | pos => exact trivial
  | neg => exact trivial
  | wrej => exact absurd rfl h

/-- Every BML derivation is a derivation in every calculus of the family, under any
substitution, and inside starred subderivations. -/
theorem Deriv.of_bml {S : System} (σ : γ → Formula α) {Γ : Set (BML.SFormula γ)}
    {c : BML.Concl γ} (h : BML.Deriv Γ c) :
    ∀ s, Deriv S s (ofBMLS σ '' Γ) (ofBMLC σ c) := by
  induction h with
  | ax hφ => exact fun s => Deriv.ax ⟨_, hφ, rfl⟩
  | weakRej _ _ ih₁ ih₂ => exact fun s => Deriv.weakRej (ih₁ s) (ih₂ s)
  | sr1 _ ih =>
    intro s
    have := ih s
    rw [Set.image_insert_eq] at this
    exact Deriv.sr1 this
  | sr2 _ ih =>
    intro s
    have := ih s
    rw [Set.image_insert_eq] at this
    exact Deriv.sr2 this
  | strongRej _ _ ih₁ ih₂ => exact fun s => Deriv.strongRej (ih₁ s) (ih₂ s)
  | sr1s hΔ hs _ ih =>
    intro s
    have := ih true
    rw [Set.image_insert_eq] at this
    exact Deriv.sr1s (Set.image_mono hΔ) (strongSet_image σ hs) this
  | sr2s hΔ hs _ ih =>
    intro s
    have := ih true
    rw [Set.image_insert_eq] at this
    exact Deriv.sr2s (Set.image_mono hΔ) (strongSet_image σ hs) this
  | posNegI _ ih => exact fun s => Deriv.posNegI (ih s)
  | posNegE _ ih => exact fun s => Deriv.posNegE (ih s)
  | negNegI _ ih => exact fun s => Deriv.negNegI (ih s)
  | negNegE _ ih => exact fun s => Deriv.negNegE (ih s)
  | andI _ _ ih₁ ih₂ => exact fun s => Deriv.andI (ih₁ s) (ih₂ s)
  | andE1 _ ih => exact fun s => Deriv.andE1 (ih s)
  | andE2 _ ih => exact fun s => Deriv.andE2 (ih s)

/-- Material equivalence on propositional formulas. -/
def biff (X Y : BML.Formula γ) : BML.Formula γ := (X.imp Y).and (Y.imp X)

@[simp] theorem eval_biff (v : BML.Valuation γ) (X Y : BML.Formula γ) :
    (biff X Y).eval v ↔ (X.eval v ↔ Y.eval v) := by
  simp only [biff, BML.Formula.eval_and, BML.Formula.eval_imp]
  tauto

/-- Classical semantic conditions on propositional skeletons. -/
macro "cpl" : tactic =>
  `(tactic| (intro v
             simp only [BML.Formula.eval_imp, BML.Formula.eval_or, BML.Formula.eval_neg,
               BML.Formula.eval_and, BML.Formula.eval_atom, eval_biff]
             tauto))

namespace Deriv

variable {S : System} {s : Bool} {Γ : Set (SFormula α)} {A B X Y Z : Formula α}

/-- Classical consequence from one asserted premiss. `X'` and `Z'` are propositional
skeletons whose atoms stand for arbitrary sentences. -/
theorem taut₁ {X' Z' : BML.Formula (Formula α)} (eX : ofBML id X' = X)
    (eZ : ofBML id Z' = Z) (hX : Deriv S s Γ (⊹X)) (h : ∀ v, X'.eval v → Z'.eval v) :
    Deriv S s Γ (⊹Z) := by
  subst eX eZ
  have d : BML.Deriv (BML.asserted {X'}) (BML.Concl.sf ⟨.pos, Z'⟩) :=
    (BML.classicality {X'} Z').1 fun v hv => h v (hv X' rfl)
  refine cut_pos hX ((Deriv.of_bml (S := S) id d s).weaken ?_)
  rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
  rw [Set.mem_singleton_iff.1 hB]
  exact Or.inl rfl

/-- Classical consequence from two asserted premisses. -/
theorem taut₂ {X' Y' Z' : BML.Formula (Formula α)} (eX : ofBML id X' = X)
    (eY : ofBML id Y' = Y) (eZ : ofBML id Z' = Z) (hX : Deriv S s Γ (⊹X))
    (hY : Deriv S s Γ (⊹Y)) (h : ∀ v, X'.eval v → Y'.eval v → Z'.eval v) :
    Deriv S s Γ (⊹Z) := by
  subst eX eY
  exact taut₁ (X' := X'.and Y') rfl eZ (andI hX hY) fun v hv => h v hv.1 hv.2

/-- Two classically incompatible asserted premisses are absurd. -/
theorem tautBot₂ {X' Y' : BML.Formula (Formula α)} (eX : ofBML id X' = X)
    (eY : ofBML id Y' = Y) (hX : Deriv S s Γ (⊹X)) (hY : Deriv S s Γ (⊹Y))
    (h : ∀ v, X'.eval v → Y'.eval v → False) : Deriv S s Γ .bot :=
  absurd_pos_posNeg
    (taut₂ (Z' := .atom X) eX eY rfl hX hY fun v hx hy => (h v hx hy).elim)
    (taut₂ (Z' := .neg (.atom X)) eX eY rfl hX hY fun v hx hy => (h v hx hy).elim)

/-- (+⊃E.): modus ponens. -/
theorem impE (h₁ : Deriv S s Γ (⊹(A ⇒ B))) (h₂ : Deriv S s Γ (⊹A)) : Deriv S s Γ (⊹B) :=
  taut₂ (X' := (BML.Formula.atom A).imp (.atom B)) (Y' := .atom A) (Z' := .atom B)
    rfl rfl rfl h₁ h₂ (by cpl)

/-- From `+(A ⊂⊃ B)` and `+A` infer `+B`. -/
theorem iffMp (h₁ : Deriv S s Γ (⊹(A ⇔ B))) (h₂ : Deriv S s Γ (⊹A)) : Deriv S s Γ (⊹B) :=
  taut₂ (X' := biff (.atom A) (.atom B)) (Y' := .atom A) (Z' := .atom B)
    rfl rfl rfl h₁ h₂ (by cpl)

/-- From `+(A ⊂⊃ B)` and `+B` infer `+A`. -/
theorem iffMpr (h₁ : Deriv S s Γ (⊹(A ⇔ B))) (h₂ : Deriv S s Γ (⊹B)) : Deriv S s Γ (⊹A) :=
  taut₂ (X' := biff (.atom A) (.atom B)) (Y' := .atom B) (Z' := .atom A)
    rfl rfl rfl h₁ h₂ (by cpl)

/-- From `+(A ⊂⊃ B)` and `+¬B` infer `+¬A`. -/
theorem iffNotMpr (h₁ : Deriv S s Γ (⊹(A ⇔ B))) (h₂ : Deriv S s Γ (⊹∼B)) :
    Deriv S s Γ (⊹∼A) :=
  taut₂ (X' := biff (.atom A) (.atom B)) (Y' := .neg (.atom B)) (Z' := .neg (.atom A))
    rfl rfl rfl h₁ h₂ (by cpl)

/-- From `+A` and `+B` infer `+(A ⊂⊃ B)`. -/
theorem iffI (h₁ : Deriv S s Γ (⊹A)) (h₂ : Deriv S s Γ (⊹B)) : Deriv S s Γ (⊹(A ⇔ B)) :=
  taut₂ (X' := .atom A) (Y' := .atom B) (Z' := biff (.atom A) (.atom B))
    rfl rfl rfl h₁ h₂ (by cpl)

end Deriv

end Multilateral.Truth
