/-
Basic Multilateral Logic (BML): derived rules.

Source: *Reasoning with Attitude*, pp. 83–84 and Figures 3.2–3.4 (pp. 90–91).

Rules that the figures print without a star are proved here for an arbitrary context `Γ`.
The derivations displayed in the book establish them only for premisses that were
themselves obtained without weakly rejected premisses; the general versions go through
`Deriv.cut`.
-/
import Multilateral.BML.Calculus

namespace Multilateral.BML

universe u

variable {α : Type u}

open Formula

namespace Deriv

variable {Γ Δ : Set (SFormula α)} {A B C : Formula α}

/-- Membership goals in explicitly listed contexts. -/
local macro "mem_ctx" : tactic =>
  `(tactic| simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])

/-- Inclusions between explicitly listed contexts. -/
local macro "sub_ctx" : tactic =>
  `(tactic| (intro x hx
             simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
             tauto))

private theorem strongSet_singleton {φ : SFormula α} (h : φ.Strong) : StrongSet {φ} := by
  rintro ψ rfl
  exact h

/-! ### Coordination -/

/-- Strong rejection implies weak rejection (p. 83). -/
theorem weakRej_of_strongRej (h : Γ ⊢ᵇ ⊟A) : Γ ⊢ᵇ ⊖A :=
  sr1 (strongRej (hyp _ _) (h.weaken_insert _))

/-- In a context without weakly rejected premisses, weak rejection is as strong as
strong rejection. This is why the starred premisses of (⊖∨I.) and (⊖⊃E.₁) do so much
work. -/
theorem strongRej_of_weakRej (hs : StrongSet Δ) (h : Δ ⊢ᵇ ⊖A) : Δ ⊢ᵇ ⊟A :=
  sr1s subset_rfl hs (weakRej (hyp _ _) (h.weaken_insert _))

/-- (Signed Reductio), p. 84. -/
theorem signedReductio (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (h : insert (⊹A) Δ ⊢ᵇ .bot) :
    Γ ⊢ᵇ ⊹∼A :=
  posNegI (sr1s hΔ hs h)

/-! ### Negation -/

/-- (DNI), p. 93. -/
theorem dni (h : Γ ⊢ᵇ ⊹A) : Γ ⊢ᵇ ⊹∼∼A := posNegI (negNegI h)

/-- (DNE), p. 93. -/
theorem dne (h : Γ ⊢ᵇ ⊹∼∼A) : Γ ⊢ᵇ ⊹A := negNegE (posNegE h)

/-- (⊖¬I.) -/
theorem wrejNegI (h : Γ ⊢ᵇ ⊹A) : Γ ⊢ᵇ ⊖∼A :=
  sr1 (strongRej (h.weaken_insert _) (posNegE (hyp _ _)))

/-- (⊖¬E.). The premiss must be derived without weakly rejected premisses. -/
theorem wrejNegE (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (h : Δ ⊢ᵇ ⊖∼A) : Γ ⊢ᵇ ⊹A :=
  sr2s hΔ hs (weakRej (posNegI (hyp _ _)) (h.weaken_insert _))

/-! ### Operations under `+` (Figure 3.2) -/

/-- (+∨I.₁) -/
theorem orI1 (h : Γ ⊢ᵇ ⊹A) : Γ ⊢ᵇ ⊹(A ⋎ B) := by
  refine cut_pos h (posNegI (sr1s (Δ := {⊹A}) (by sub_ctx)
    (strongSet_singleton (SFormula.strong_pos _)) ?_))
  exact strongRej (ax (by mem_ctx)) (posNegE (andE1 (hyp _ _)))

/-- (+∨I.₂) -/
theorem orI2 (h : Γ ⊢ᵇ ⊹B) : Γ ⊢ᵇ ⊹(A ⋎ B) := by
  refine cut_pos h (posNegI (sr1s (Δ := {⊹B}) (by sub_ctx)
    (strongSet_singleton (SFormula.strong_pos _)) ?_))
  exact strongRej (ax (by mem_ctx)) (posNegE (andE2 (hyp _ _)))

/-- (+∨E.). The two case subderivations must not use weakly rejected premisses; the major
premiss is unrestricted. -/
theorem orE (h : Γ ⊢ᵇ ⊹(A ⋎ B)) (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ)
    (hA : insert (⊹A) Δ ⊢ᵇ ⊹C) (hB : insert (⊹B) Δ ⊢ᵇ ⊹C) : Γ ⊢ᵇ ⊹C := by
  refine cut_pos h (sr2s (Δ := insert (⊹(A ⋎ B)) Δ) (Set.insert_subset_insert hΔ)
    (hs.insert (SFormula.strong_pos _)) ?_)
  -- Context: `−C, +(A ∨ B), Δ`.
  have hsC : StrongSet (insert (⊟C) Δ) := hs.insert (SFormula.strong_neg _)
  have hnA : insert (⊟C) (insert (⊹(A ⋎ B)) Δ) ⊢ᵇ ⊟A :=
    sr1s (Δ := insert (⊟C) Δ) (by sub_ctx) hsC
      (strongRej (hA.weaken (by sub_ctx)) (ax (by mem_ctx)))
  have hnB : insert (⊟C) (insert (⊹(A ⋎ B)) Δ) ⊢ᵇ ⊟B :=
    sr1s (Δ := insert (⊟C) Δ) (by sub_ctx) hsC
      (strongRej (hB.weaken (by sub_ctx)) (ax (by mem_ctx)))
  exact strongRej (andI (posNegI hnA) (posNegI hnB)) (posNegE (ax (Or.inr (Or.inl rfl))))

/-- (+⊃I.). The subderivation must not use weakly rejected premisses. -/
theorem impI (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (h : insert (⊹A) Δ ⊢ᵇ ⊹B) : Γ ⊢ᵇ ⊹(A ⇒ B) := by
  refine posNegI (sr1s hΔ hs ?_)
  have hB : insert (⊹(A ⋏ ∼B)) Δ ⊢ᵇ ⊹B :=
    cut_pos (andE1 (hyp _ _)) (h.weaken (by sub_ctx))
  exact strongRej hB (posNegE (andE2 (hyp _ _)))

/-- (+⊃E.): modus ponens. -/
theorem impE (h₁ : Γ ⊢ᵇ ⊹(A ⇒ B)) (h₂ : Γ ⊢ᵇ ⊹A) : Γ ⊢ᵇ ⊹B := by
  refine trans (Δ := {⊹(A ⇒ B), ⊹A}) ?_ ?_
  · rintro ψ (rfl | rfl)
    exacts [h₁, h₂]
  · refine sr2s subset_rfl ?_ ?_
    · rintro ψ (rfl | rfl) <;> simp
    · have hA : insert (⊟B) {⊹(A ⇒ B), ⊹A} ⊢ᵇ ⊹A := ax (Or.inr (Or.inr rfl))
      have hI : insert (⊟B) {⊹(A ⇒ B), ⊹A} ⊢ᵇ ⊹∼(A ⋏ ∼B) := ax (Or.inr (Or.inl rfl))
      exact strongRej (andI hA (posNegI (hyp _ _))) (posNegE hI)

/-- (Reductio), p. 93: from `+(A ⇒ ¬A)` infer `+¬A`. -/
theorem reductio (h : Γ ⊢ᵇ ⊹(A ⇒ ∼A)) : Γ ⊢ᵇ ⊹∼A := by
  refine cut_pos h (signedReductio (Δ := {⊹(A ⇒ ∼A)}) (by sub_ctx)
    (strongSet_singleton (SFormula.strong_pos _)) ?_)
  exact strongRej (hyp _ _) (posNegE (impE (ax (by mem_ctx)) (hyp _ _)))

/-! ### Operations under `−` (Figure 3.3) -/

/-- (−∧I.₁) -/
theorem negAndI1 (h : Γ ⊢ᵇ ⊟A) : Γ ⊢ᵇ ⊟(A ⋏ B) := by
  refine cut_neg h (sr1s (Δ := {⊟A}) (by sub_ctx)
    (strongSet_singleton (SFormula.strong_neg _)) ?_)
  exact strongRej (andE1 (hyp _ _)) (ax (by mem_ctx))

/-- (−∧I.₂) -/
theorem negAndI2 (h : Γ ⊢ᵇ ⊟B) : Γ ⊢ᵇ ⊟(A ⋏ B) := by
  refine cut_neg h (sr1s (Δ := {⊟B}) (by sub_ctx)
    (strongSet_singleton (SFormula.strong_neg _)) ?_)
  exact strongRej (andE2 (hyp _ _)) (ax (by mem_ctx))

/-- (−∧E.). The two case subderivations must not use weakly rejected premisses; the major
premiss is unrestricted. -/
theorem negAndE (h : Γ ⊢ᵇ ⊟(A ⋏ B)) (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ)
    (hA : insert (⊟A) Δ ⊢ᵇ ⊹C) (hB : insert (⊟B) Δ ⊢ᵇ ⊹C) : Γ ⊢ᵇ ⊹C := by
  refine cut_neg h (sr2s (Δ := insert (⊟(A ⋏ B)) Δ) (Set.insert_subset_insert hΔ)
    (hs.insert (SFormula.strong_neg _)) ?_)
  -- Context: `−C, −(A ∧ B), Δ`.
  have hsC : StrongSet (insert (⊟C) Δ) := hs.insert (SFormula.strong_neg _)
  have hpA : insert (⊟C) (insert (⊟(A ⋏ B)) Δ) ⊢ᵇ ⊹A :=
    sr2s (Δ := insert (⊟C) Δ) (by sub_ctx) hsC
      (strongRej (hA.weaken (by sub_ctx)) (ax (by mem_ctx)))
  have hpB : insert (⊟C) (insert (⊟(A ⋏ B)) Δ) ⊢ᵇ ⊹B :=
    sr2s (Δ := insert (⊟C) Δ) (by sub_ctx) hsC
      (strongRej (hB.weaken (by sub_ctx)) (ax (by mem_ctx)))
  exact strongRej (andI hpA hpB) (ax (by mem_ctx))

/-- (−∨I.) -/
theorem negOrI (h₁ : Γ ⊢ᵇ ⊟A) (h₂ : Γ ⊢ᵇ ⊟B) : Γ ⊢ᵇ ⊟(A ⋎ B) :=
  negNegI (andI (posNegI h₁) (posNegI h₂))

/-- (−∨E.₁) -/
theorem negOrE1 (h : Γ ⊢ᵇ ⊟(A ⋎ B)) : Γ ⊢ᵇ ⊟A := posNegE (andE1 (negNegE h))

/-- (−∨E.₂) -/
theorem negOrE2 (h : Γ ⊢ᵇ ⊟(A ⋎ B)) : Γ ⊢ᵇ ⊟B := posNegE (andE2 (negNegE h))

/-- (−⊃I.) -/
theorem negImpI (h₁ : Γ ⊢ᵇ ⊹A) (h₂ : Γ ⊢ᵇ ⊟B) : Γ ⊢ᵇ ⊟(A ⇒ B) :=
  negNegI (andI h₁ (posNegI h₂))

/-- (−⊃E.₁) -/
theorem negImpE1 (h : Γ ⊢ᵇ ⊟(A ⇒ B)) : Γ ⊢ᵇ ⊹A := andE1 (negNegE h)

/-- (−⊃E.₂) -/
theorem negImpE2 (h : Γ ⊢ᵇ ⊟(A ⇒ B)) : Γ ⊢ᵇ ⊟B := posNegE (andE2 (negNegE h))

/-! ### Operations under `⊖` (Figure 3.4) -/

/-- (⊖∧I.₁) -/
theorem wrejAndI1 (h : Γ ⊢ᵇ ⊖A) : Γ ⊢ᵇ ⊖(A ⋏ B) :=
  sr1 (weakRej (andE1 (hyp _ _)) (h.weaken_insert _))

/-- (⊖∧I.₂) -/
theorem wrejAndI2 (h : Γ ⊢ᵇ ⊖B) : Γ ⊢ᵇ ⊖(A ⋏ B) :=
  sr1 (weakRej (andE2 (hyp _ _)) (h.weaken_insert _))

/-- (⊖∨E.₁) -/
theorem wrejOrE1 (h : Γ ⊢ᵇ ⊖(A ⋎ B)) : Γ ⊢ᵇ ⊖A :=
  sr1 (weakRej (orI1 (hyp _ _)) (h.weaken_insert _))

/-- (⊖∨E.₂) -/
theorem wrejOrE2 (h : Γ ⊢ᵇ ⊖(A ⋎ B)) : Γ ⊢ᵇ ⊖B :=
  sr1 (weakRej (orI2 (hyp _ _)) (h.weaken_insert _))

/-- (⊖∧E.). No restriction is needed on the case subderivations (p. 92). -/
theorem wrejAndE (h : Γ ⊢ᵇ ⊖(A ⋏ B)) (hA : insert (⊖A) Γ ⊢ᵇ ⊹C)
    (hB : insert (⊖B) Γ ⊢ᵇ ⊹C) : Γ ⊢ᵇ ⊹C := by
  refine sr2 ?_
  have hpA : insert (⊖C) Γ ⊢ᵇ ⊹A :=
    sr2 (weakRej (hA.weaken (by sub_ctx)) (ax (by mem_ctx)))
  have hpB : insert (⊖C) Γ ⊢ᵇ ⊹B :=
    sr2 (weakRej (hB.weaken (by sub_ctx)) (ax (by mem_ctx)))
  exact weakRej (andI hpA hpB) (h.weaken_insert _)

/-- (⊖∨I.). Both premisses must be derived without weakly rejected premisses. -/
theorem wrejOrI (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (hA : Δ ⊢ᵇ ⊖A) (hB : Δ ⊢ᵇ ⊖B) :
    Γ ⊢ᵇ ⊖(A ⋎ B) :=
  (weakRej_of_strongRej
    (negOrI (strongRej_of_weakRej hs hA) (strongRej_of_weakRej hs hB))).weaken hΔ

/-- (⊖⊃I.) -/
theorem wrejImpI (h₁ : Γ ⊢ᵇ ⊹A) (h₂ : Γ ⊢ᵇ ⊖B) : Γ ⊢ᵇ ⊖(A ⇒ B) :=
  sr1 (weakRej (impE (hyp _ _) (h₁.weaken_insert _)) (h₂.weaken_insert _))

/-- (⊖⊃E.₁). The premiss must be derived without weakly rejected premisses. -/
theorem wrejImpE1 (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (h : Δ ⊢ᵇ ⊖(A ⇒ B)) : Γ ⊢ᵇ ⊹A :=
  sr2s hΔ hs (weakRej (posNegI (negAndI1 (hyp _ _))) (h.weaken_insert _))

/-- (⊖⊃E.₂) -/
theorem wrejImpE2 (h : Γ ⊢ᵇ ⊖(A ⇒ B)) : Γ ⊢ᵇ ⊖B :=
  sr1 (weakRej (posNegI (negAndI2 (negNegI (hyp _ _)))) (h.weaken_insert _))

/-! ### Opposition (§3.7, p. 86)

Assertion and weak rejection are contradictories in this sense: asserting is absurd exactly
when one is committed to weakly rejecting, and conversely. -/

/-- Asserting `A` is absurd just in case one is committed to weakly rejecting it. -/
theorem pos_absurd_iff : insert (⊹A) Γ ⊢ᵇ .bot ↔ Γ ⊢ᵇ ⊖A :=
  ⟨sr1, fun h => weakRej (hyp _ _) (h.weaken_insert _)⟩

/-- Weakly rejecting `A` is absurd just in case one is committed to asserting it. -/
theorem wrej_absurd_iff : insert (⊖A) Γ ⊢ᵇ .bot ↔ Γ ⊢ᵇ ⊹A :=
  ⟨sr2, fun h => weakRej (h.weaken_insert _) (hyp _ _)⟩

/-! ### Mixed inferences (§3.4 and §3.6) -/

/-- The mixed inference (4), p. 76, for strong rejection: from `+(A ⊃ B)` and `−B`
infer `−A`. -/
theorem mixedModusTollens (h₁ : Γ ⊢ᵇ ⊹(A ⇒ B)) (h₂ : Γ ⊢ᵇ ⊟B) : Γ ⊢ᵇ ⊟A := by
  refine trans (Δ := {⊹(A ⇒ B), ⊟B}) ?_ ?_
  · rintro ψ (rfl | rfl)
    exacts [h₁, h₂]
  · refine sr1s subset_rfl ?_ ?_
    · rintro ψ (rfl | rfl) <;> simp
    · have hI : insert (⊹A) {⊹(A ⇒ B), ⊟B} ⊢ᵇ ⊹(A ⇒ B) := ax (Or.inr (Or.inl rfl))
      have hB : insert (⊹A) {⊹(A ⇒ B), ⊟B} ⊢ᵇ ⊟B := ax (Or.inr (Or.inr rfl))
      exact strongRej (impE hI (hyp _ _)) hB

/-- The mixed inferences (8) and (9), p. 79, for weak rejection: from `+(A ⊃ B)` and `⊖B`
infer `⊖A`. -/
theorem mixedModusTollens_weak (h₁ : Γ ⊢ᵇ ⊹(A ⇒ B)) (h₂ : Γ ⊢ᵇ ⊖B) : Γ ⊢ᵇ ⊖A :=
  sr1 (weakRej (impE (h₁.weaken_insert _) (hyp _ _)) (h₂.weaken_insert _))

end Deriv

end Multilateral.BML
