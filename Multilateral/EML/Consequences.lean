/-
Epistemic Multilateral Logic (EML): derivations the book displays, and what it concludes
from soundness.

Source: *Reasoning with Attitude*, §4.5 (p. 114), §4.6 (pp. 119–123) and §4.8 (p. 127).
-/
import Multilateral.EML.Soundness

namespace Multilateral.EML

universe u

variable {α : Type u}

open Formula

namespace Deriv

variable {m : Mode} {Γ Δ : Set (SFormula α)} {A : Formula α}

/-! ### Subalternity and negation under the weak signs

None of these uses a `◇`-elimination, so they hold in either mode. -/

/-- (SA₁), p. 112: strong assertion implies weak assertion. -/
theorem wass_of_pos (h : Deriv m Γ (⊹A)) : Deriv m Γ (⊕A) :=
  sr4 (strongRej (h.weaken_insert _) (hyp _ _))

/-- Strong rejection implies weak rejection. -/
theorem wrej_of_neg (h : Deriv m Γ (⊟A)) : Deriv m Γ (⊖A) :=
  sr1 (strongRej (hyp _ _) (h.weaken_insert _))

/-- (⊖¬I.), p. 114. -/
theorem wrejNegI (h : Deriv m Γ (⊕A)) : Deriv m Γ (⊖∼A) :=
  sr1 (weakAss (h.weaken_insert _) (posNegE (hyp _ _)))

/-- (⊖¬E.), p. 114. -/
theorem wrejNegE (h : Deriv m Γ (⊖∼A)) : Deriv m Γ (⊕A) :=
  sr4 (weakRej (posNegI (hyp _ _)) (h.weaken_insert _))

/-- (⊕¬I.), p. 114. -/
theorem wassNegI (h : Deriv m Γ (⊖A)) : Deriv m Γ (⊕∼A) :=
  sr4 (weakRej (negNegE (hyp _ _)) (h.weaken_insert _))

/-- (⊕¬E.), p. 114. -/
theorem wassNegE (h : Deriv m Γ (⊕∼A)) : Deriv m Γ (⊖A) :=
  sr1 (weakAss (h.weaken_insert _) (negNegI (hyp _ _)))

/-! ### Must -/

/-- (+□E.), epistemic weakening (p. 120). It uses no `◇`-elimination, so it holds in
either mode: in the book's terms, it preserves evidence. -/
theorem boxE (h : Deriv m Γ (⊹□A)) : Deriv m Γ (⊹A) := by
  have h' : Deriv m (insert (⊖A) Γ) (⊟◇∼A) := posNegE (h.weaken_insert _)
  exact sr2 (strongRej (posDiaI (wassNegI (hyp _ _))) h')

/-- (+□I.), epistemic strengthening (p. 120). The derivation uses (⊕◇E.). -/
theorem boxI (h : Γ ⊢ᵉ ⊹A) : Γ ⊢ᵉ ⊹□A := by
  have h' : insert (⊖∼◇∼A) Γ ⊢ᵉ ⊖A := wassNegE (wassDiaE (wrejNegE (hyp _ _)))
  have h'' : Γ ⊢ᵉ ⊹∼◇∼A := sr2 (weakRej (h.weaken_insert _) h')
  exact h''

/-! ### Epistemic contradictions -/

/-- Asserting `◇A` and asserting `¬A` is absurd (p. 123). -/
theorem absurd_of_posDia_posNeg (h₁ : Γ ⊢ᵉ ⊹◇A) (h₂ : Γ ⊢ᵉ ⊹∼A) : Γ ⊢ᵉ .bot :=
  weakAss (posDiaE h₁) (posNegE h₂)

/-- Yalcinean sentences are absurd (p. 127): `+(A ∧ ◇¬A) ⊢ ⊥`. -/
theorem absurd_of_yalcinean (h : Γ ⊢ᵉ ⊹(A ⋏ ◇∼A)) : Γ ⊢ᵉ .bot :=
  weakRej (andE1 h) (wassNegE (posDiaE (andE2 h)))

/-- (EML reductio), p. 123: reductio is available for subderivations that use neither
weak premisses nor `◇`-eliminations. -/
theorem emlReductio (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (h : insert (⊹A) Δ ⊢° .bot) :
    Deriv m Γ (⊹∼A) :=
  posNegI (sr1s hΔ hs h)

end Deriv

/-! ### Consequences of soundness -/

/-- A universal model with two points, in which the atoms are true at one and false at the
other. -/
private def twoPoint (α : Type u) : Bool → Valuation α := fun b _ => b = true

private theorem usat_twoPoint (p : α) :
    ∀ ψ ∈ ({⊹◇(atom p)} : Set (SFormula α)), USat (twoPoint α) ψ := by
  rintro ψ rfl
  exact fun _ => ⟨true, rfl⟩

/-- No modal collapse (p. 122): `+◇p ⊬ +p`. -/
theorem no_modal_collapse (p : α) : ¬ ({⊹◇(atom p)} ⊢ᵉ ⊹(atom p)) := fun h =>
  Bool.false_ne_true (soundness_universal h (twoPoint α) (usat_twoPoint p) false)

/-- The unrestricted meta-rule of reductio fails in EML (p. 123): `+◇p, +¬p ⊢ ⊥`, but
`+◇p ⊬ +¬¬p`. -/
theorem reductio_metarule_fails (p : α) :
    insert (⊹∼(atom p)) {⊹◇(atom p)} ⊢ᵉ .bot ∧ ¬ ({⊹◇(atom p)} ⊢ᵉ ⊹∼∼(atom p)) := by
  refine ⟨Deriv.absurd_of_posDia_posNeg (Deriv.ax (Or.inr rfl)) (Deriv.hyp _ _), fun h => ?_⟩
  exact soundness_universal h (twoPoint α) (usat_twoPoint p) false Bool.false_ne_true

/-- Epistemic strengthening cannot be derived without a `◇`-elimination (pp. 120, 122):
`+p ⊢ +□p` has no derivation in mode `free`. In the book's terms, (+□I.) does not preserve
evidence, which is what blocks Schulz's collapse argument inside Smileian reductio*. -/
theorem boxI_needs_diaE (p : α) : ¬ ({⊹(atom p)} ⊢° ⊹□(atom p)) := by
  intro h
  -- One point where every atom is true, and everything is deemed possible.
  have hl : LowerBound (fun _ : Formula α => True) (fun (_ : Unit) (_ : α) => True) :=
    fun _ _ => trivial
  have hΓ : ∀ ψ ∈ ({⊹(atom p)} : Set (SFormula α)),
      WSat (fun _ : Formula α => True) (fun (_ : Unit) (_ : α) => True) ψ := by
    rintro ψ rfl
    exact fun _ => trivial
  exact soundness_free h _ _ hl hΓ () trivial

end Multilateral.EML
