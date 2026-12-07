/-
Basic Multilateral Logic (BML): the logic of assertion is classical, but the classical
meta-rules fail in the presence of weak rejections.

Source: *Reasoning with Attitude*, Theorem 3.6.1 and the remarks following it, p. 85.
-/
import Multilateral.BML.Completeness

namespace Multilateral.BML

universe u

variable {α : Type u}

open Formula PointedModel

/-- The premisses `{+B ∣ B ∈ Γ}`. -/
def asserted (Γ : Set (Formula α)) : Set (SFormula α) := (fun B => ⊹B) '' Γ

theorem strongSet_asserted (Γ : Set (Formula α)) : StrongSet (asserted Γ) := by
  rintro _ ⟨B, _, rfl⟩
  exact SFormula.strong_pos B

/-- **Theorem 3.6.1**: the valid arguments of the logic of assertion are exactly the
classically valid ones. No assumption on the number of atoms is needed. -/
theorem classicality (Γ : Set (Formula α)) (A : Formula α) :
    Γ ⊨ᶜ A ↔ asserted Γ ⊢ᵇ ⊹A := by
  constructor
  · intro h
    by_contra hnd
    have hc : Consistent (insert (⊟A) (asserted Γ)) := fun hb =>
      hnd (Deriv.sr2s subset_rfl (strongSet_asserted Γ) hb)
    obtain ⟨v, hp, hn⟩ := exists_valuation_of_strong
      ((strongSet_asserted Γ).insert (SFormula.strong_neg A)) hc
    exact hn A (Or.inl rfl) (h v fun B hB => hp B (Or.inr ⟨B, hB, rfl⟩))
  · intro h v hv
    have hV : (const v).Models (asserted Γ) := by
      rintro _ ⟨B, hB, rfl⟩
      exact fun _ => hv B hB
    exact soundness h (const v) hV 0

/-! ### Failure of the unrestricted meta-rules -/

/-- A model in which the atoms are true at point `0` and false elsewhere. -/
private def splitModel (α : Type u) : PointedModel α := fun n _ => n = 0

/-- A sentence and its negation can be weakly rejected together. -/
theorem consistent_wrej_wrejNeg (p : α) : Consistent {⊖(atom p), ⊖∼(atom p)} := by
  refine consistent_of_models (V := splitModel α) ?_
  rintro ψ (rfl | rfl)
  · exact ⟨1, by simp [splitModel]⟩
  · exact ⟨0, by simp [splitModel]⟩

/-- The unrestricted meta-rule of reductio fails (p. 85): `⊖p, +p ⊢ ⊥`, but `⊖p ⊬ +¬p`. -/
theorem reductio_metarule_fails (p : α) :
    insert (⊹(atom p)) {⊖(atom p)} ⊢ᵇ .bot ∧ ¬ ({⊖(atom p)} ⊢ᵇ ⊹∼(atom p)) := by
  refine ⟨Deriv.weakRej (Deriv.hyp _ _) (Deriv.ax (Or.inr rfl)), fun h => ?_⟩
  have hV : (splitModel α).Models {⊖(atom p)} := by
    rintro ψ rfl
    exact ⟨1, by simp [splitModel]⟩
  exact soundness h (splitModel α) hV 0 rfl

/-- (⊖¬E.) needs its restriction: `⊖¬p ⊬ +p`. -/
theorem wrejNegE_needs_star (p : α) : ¬ ({⊖∼(atom p)} ⊢ᵇ ⊹(atom p)) := by
  intro h
  have hV : (splitModel α).Models {⊖∼(atom p)} := by
    rintro ψ rfl
    exact ⟨0, by simp [splitModel]⟩
  have := soundness h (splitModel α) hV 1
  simp [splitModel] at this

/-- (⊖∨I.) needs its restriction: `⊖p, ⊖¬p ⊬ ⊖(p ∨ ¬p)`. -/
theorem wrejOrI_needs_star (p : α) :
    ¬ ({⊖(atom p), ⊖∼(atom p)} ⊢ᵇ ⊖(atom p ⋎ ∼(atom p))) := by
  intro h
  have hV : (splitModel α).Models {⊖(atom p), ⊖∼(atom p)} := by
    rintro ψ (rfl | rfl)
    · exact ⟨1, by simp [splitModel]⟩
    · exact ⟨0, by simp [splitModel]⟩
  obtain ⟨x, hx⟩ := soundness h (splitModel α) hV
  exact hx ((eval_or _ _ _).2 (em _))

/-- (⊖⊃E.₁) needs its restriction: `⊖(p ⊃ ¬p) ⊬ +p`. -/
theorem wrejImpE1_needs_star (p : α) :
    ¬ ({⊖(atom p ⇒ ∼(atom p))} ⊢ᵇ ⊹(atom p)) := by
  intro h
  have hV : (splitModel α).Models {⊖(atom p ⇒ ∼(atom p))} := by
    rintro ψ rfl
    exact ⟨0, by simp [splitModel]⟩
  have := soundness h (splitModel α) hV 1
  simp [splitModel] at this

/-- The unrestricted meta-rule of conditional proof fails (p. 85): `⊖p, +p ⊢ +¬p`, but
`⊖p ⊬ +(p ⊃ ¬p)`. -/
theorem conditionalProof_metarule_fails (p : α) :
    insert (⊹(atom p)) {⊖(atom p)} ⊢ᵇ ⊹∼(atom p) ∧
      ¬ ({⊖(atom p)} ⊢ᵇ ⊹(atom p ⇒ ∼(atom p))) := by
  have hbot : insert (⊹(atom p)) {⊖(atom p)} ⊢ᵇ .bot :=
    Deriv.weakRej (Deriv.hyp _ _) (Deriv.ax (Or.inr rfl))
  refine ⟨hbot.explosion _, fun h => ?_⟩
  have hV : (splitModel α).Models {⊖(atom p)} := by
    rintro ψ rfl
    exact ⟨1, by simp [splitModel]⟩
  have := soundness h (splitModel α) hV 0
  simp [splitModel] at this

/-- The unrestricted meta-rule of proof by cases fails (p. 85): from `⊖p, ⊖¬p` one has
`+(p ∨ ¬p)`, and `+p` follows from each of `+p` and `+¬p`, but `+p` does not follow. -/
theorem proofByCases_metarule_fails (p : α) :
    ({⊖(atom p), ⊖∼(atom p)} : Set (SFormula α)) ⊢ᵇ ⊹(atom p ⋎ ∼(atom p)) ∧
      insert (⊹(atom p)) {⊖(atom p), ⊖∼(atom p)} ⊢ᵇ ⊹(atom p) ∧
      insert (⊹∼(atom p)) {⊖(atom p), ⊖∼(atom p)} ⊢ᵇ ⊹(atom p) ∧
      ¬ (({⊖(atom p), ⊖∼(atom p)} : Set (SFormula α)) ⊢ᵇ ⊹(atom p)) := by
  refine ⟨?_, Deriv.hyp _ _, ?_, fun h => ?_⟩
  · have hc : (∅ : Set (Formula α)) ⊨ᶜ atom p ⋎ ∼(atom p) := fun v _ =>
      (eval_or _ _ _).2 (em _)
    refine ((classicality _ _).1 hc).weaken ?_
    rintro _ ⟨B, hB, -⟩
    exact absurd hB (Set.notMem_empty B)
  · have hbot : insert (⊹∼(atom p)) {⊖(atom p), ⊖∼(atom p)} ⊢ᵇ .bot :=
      Deriv.weakRej (Deriv.hyp _ _) (Deriv.ax (Or.inr (Or.inr rfl)))
    exact hbot.explosion _
  · have hV : (splitModel α).Models {⊖(atom p), ⊖∼(atom p)} := by
      rintro ψ (rfl | rfl)
      · exact ⟨1, by simp [splitModel]⟩
      · exact ⟨0, by simp [splitModel]⟩
    have := soundness h (splitModel α) hV 1
    simp [splitModel] at this

/-- Agnosticism: with no other commitments it is consistent to assert `p` and consistent to
weakly reject `p`. So the gloss on p. 86, "it is consistent to assert a sentence just in
case it is absurd to weakly reject it", cannot be read as a biconditional about what is
consistent with one's commitments; see `Deriv.pos_absurd_iff` for what does hold. -/
theorem consistent_pos_and_consistent_wrej (p : α) :
    Consistent {⊹(atom p)} ∧ Consistent {⊖(atom p)} := by
  constructor
  · refine consistent_of_models (V := const fun _ => True) ?_
    rintro ψ rfl
    exact fun _ => trivial
  · refine consistent_of_models (V := const fun _ => False) ?_
    rintro ψ rfl
    exact ⟨0, id⟩

end Multilateral.BML
