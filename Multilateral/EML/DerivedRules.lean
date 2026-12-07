/-
Epistemic Multilateral Logic (EML): derived rules.

Source: *Reasoning with Attitude*, Figures 4.4–4.7 (pp. 132–133), the rules displayed in
§4.4–4.5 (pp. 111–115), and the Boolean rules of Figures 3.2–3.4, which the book carries
over to EML with the star reinterpreted (p. 131).

A rule stated for an arbitrary mode `m` is derived without the `◇`-eliminations (+◇E.)
and (⊕◇E.), so it may be used inside a starred subderivation: in the book's terms it
preserves evidence. A rule stated only for `⊢ᵉ` uses one of them, and the last section
shows that it has to.
-/
import Multilateral.EML.Consequences

namespace Multilateral.EML

universe u

variable {α : Type u}

open Formula

/-- The contradictory of a signed sentence: `+` and `⊖` are opposed, and so are `−` and
`⊕` (Figure 4.1). -/
def SFormula.contra : SFormula α → SFormula α
  | ⟨.pos, A⟩ => ⊖A
  | ⟨.neg, A⟩ => ⊕A
  | ⟨.wrej, A⟩ => ⊹A
  | ⟨.wass, A⟩ => ⊟A

namespace Deriv

variable {m : Mode} {Γ Δ : Set (SFormula α)} {A B C : Formula α} {φ : SFormula α}
  {c : Concl α}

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

private theorem strongSet_pair {φ ψ : SFormula α} (hφ : φ.Strong) (hψ : ψ.Strong) :
    StrongSet {φ, ψ} := by
  rintro χ (rfl | rfl)
  exacts [hφ, hψ]

/-! ### Structural rules -/

/-- The four Smileian reductio rules as one: to derive `φ`, derive absurdity from its
contradictory. -/
theorem raa (h : Deriv m (insert φ.contra Γ) .bot) : Deriv m Γ φ := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact sr2 h
  | neg => exact sr3 h
  | wrej => exact sr1 h
  | wass => exact sr4 h

/-- (Weak Rejection) and (Weak Assertion) as one: contradictories are jointly absurd. -/
theorem contradiction (h₁ : Deriv m Γ φ) (h₂ : Deriv m Γ φ.contra) : Deriv m Γ .bot := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact weakRej h₁ h₂
  | neg => exact weakAss h₂ h₁
  | wrej => exact weakRej h₂ h₁
  | wass => exact weakAss h₁ h₂

/-- From absurdity, anything follows. -/
theorem exFalso (h : Deriv m Γ .bot) (c : Concl α) : Deriv m Γ c := by
  cases c with
  | bot => exact h
  | sf φ => exact raa (h.weaken_insert _)

/-- Turn a derivation of `ψ` into a derivation of absurdity from the contradictory
of `ψ`. -/
private theorem toBot {ψ χ : SFormula α} (h : Deriv m (insert χ Γ) ψ) :
    Deriv m (insert χ (insert ψ.contra Γ)) .bot :=
  contradiction (h.weaken (Set.insert_subset_insert (Set.subset_insert _ _)))
    (ax (Or.inr (Or.inl rfl)))

/-- **Cut**: a derivable signed sentence may be used as an additional premiss. -/
theorem cut (h₁ : Deriv m Γ φ) (h₂ : Deriv m (insert φ Γ) c) : Deriv m Γ c := by
  cases c with
  | bot => exact cut_bot h₁ h₂
  | sf ψ => exact raa (cut_bot (h₁.weaken_insert _) (toBot h₂))

/-- **Transitivity**: if everything in `Δ` is derivable from `Γ`, then so is everything
derivable from `Δ`. -/
theorem trans (h₁ : ∀ ψ ∈ Δ, Deriv m Γ ψ) (h₂ : Deriv m Δ c) : Deriv m Γ c := by
  obtain ⟨Δ₀, hΔ₀, hfin, d⟩ := h₂.finite_support
  suffices key : ∀ Γ' : Set (SFormula α), Γ ⊆ Γ' → Deriv m (Δ₀ ∪ Γ') c → Deriv m Γ' c from
    key Γ subset_rfl (d.weaken Set.subset_union_left)
  clear d
  induction Δ₀, hfin using Set.Finite.induction_on with
  | empty => intro Γ' _ d; simpa using d
  | @insert ψ S _ _ ih =>
    intro Γ' hΓ' d
    have hψ : Deriv m Γ' ψ := (h₁ ψ (hΔ₀ (Set.mem_insert ψ S))).weaken hΓ'
    refine cut hψ (ih ((Set.subset_insert ψ S).trans hΔ₀) (insert ψ Γ')
      (hΓ'.trans (Set.subset_insert ψ Γ')) (d.weaken ?_))
    rintro χ (hχ | hχ)
    · rcases hχ with rfl | hχ
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hχ
    · exact Or.inr (Or.inr hχ)

/-! ### Coordination (Figure 4.4 and p. 111) -/

/-- Bilateral excluded middle for `+` and `⊖` (p. 111). -/
theorem bem_pos_wrej (h₁ : Deriv m (insert (⊹A) Γ) c) (h₂ : Deriv m (insert (⊖A) Γ) c) :
    Deriv m Γ c := by
  cases c with
  | bot => exact cut_bot (sr1 h₁) h₂
  | sf ψ => exact raa (cut_bot (sr1 (toBot h₁)) (toBot h₂))

/-- Bilateral excluded middle for `−` and `⊕`. -/
theorem bem_neg_wass (h₁ : Deriv m (insert (⊟A) Γ) c) (h₂ : Deriv m (insert (⊕A) Γ) c) :
    Deriv m Γ c := by
  cases c with
  | bot => exact cut_bot (sr4 h₁) h₂
  | sf ψ => exact raa (cut_bot (sr4 (toBot h₁)) (toBot h₂))

/-- (SC): weak assertion and weak rejection are subcontraries. -/
theorem sc (h₁ : Deriv m (insert (⊕A) Γ) c) (h₂ : Deriv m (insert (⊖A) Γ) c) :
    Deriv m Γ c := by
  cases c with
  | bot => exact cut_bot (wrej_of_neg (sr3 h₁)) h₂
  | sf ψ => exact raa (cut_bot (wrej_of_neg (sr3 (toBot h₁))) (toBot h₂))

/-- (SA₁*): weak assertion is closed under evidence-preserving consequence. -/
theorem sa1Star (h : Deriv m Γ (⊕A)) (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ)
    (hB : insert (⊹A) Δ ⊢° ⊹B) : Deriv m Γ (⊕B) := by
  refine sr4 (weakAss (h.weaken_insert _) (sr1s (Δ := insert (⊟B) Δ)
    (Set.insert_subset_insert hΔ) (hs.insert (SFormula.strong_neg _)) ?_))
  exact strongRej (hB.weaken (by sub_ctx)) (ax (by mem_ctx))

/-- (SA₁*) with absurdity as conclusion. -/
theorem sa1Star_bot (h : Deriv m Γ (⊕A)) (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ)
    (hB : insert (⊹A) Δ ⊢° .bot) : Deriv m Γ .bot :=
  weakAss h (sr1s hΔ hs hB)

/-- (SA₂*): weak rejection is closed under evidence-preserving consequence. -/
theorem sa2Star (h : Deriv m Γ (⊖A)) (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ)
    (hB : insert (⊟A) Δ ⊢° ⊟B) : Deriv m Γ (⊖B) := by
  refine sr1 (weakRej (sr2s (Δ := insert (⊹B) Δ) (Set.insert_subset_insert hΔ)
    (hs.insert (SFormula.strong_pos _)) ?_) (h.weaken_insert _))
  exact strongRej (ax (by mem_ctx)) (hB.weaken (by sub_ctx))

/-- (SA₂*) with absurdity as conclusion. -/
theorem sa2Star_bot (h : Deriv m Γ (⊖A)) (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ)
    (hB : insert (⊟A) Δ ⊢° .bot) : Deriv m Γ .bot :=
  weakRej (sr2s hΔ hs hB) h

/-- In a strong context, with no `◇`-eliminations, weak rejection is as strong as strong
rejection. -/
theorem neg_of_wrej (hs : StrongSet Δ) (h : Δ ⊢° ⊖A) : Deriv m Δ (⊟A) :=
  sr1s subset_rfl hs (weakRej (hyp _ _) (h.weaken_insert _))

/-- In a strong context, with no `◇`-eliminations, weak assertion is as strong as strong
assertion. -/
theorem pos_of_wass (hs : StrongSet Δ) (h : Δ ⊢° ⊕A) : Deriv m Δ (⊹A) :=
  sr2s subset_rfl hs (weakAss (h.weaken_insert _) (hyp _ _))

/-! ### Boolean connectives under `+` (Figure 3.2) -/

/-- (DNI) -/
theorem dni (h : Deriv m Γ (⊹A)) : Deriv m Γ (⊹∼∼A) := posNegI (negNegI h)

/-- (DNE) -/
theorem dne (h : Deriv m Γ (⊹∼∼A)) : Deriv m Γ (⊹A) := negNegE (posNegE h)

/-- (+∨I.₁) -/
theorem orI1 (h : Deriv m Γ (⊹A)) : Deriv m Γ (⊹(A ⋎ B)) := by
  refine cut h (posNegI (sr1s (Δ := {⊹A}) (by sub_ctx)
    (strongSet_singleton (SFormula.strong_pos _)) ?_))
  exact strongRej (ax (by mem_ctx)) (posNegE (andE1 (hyp _ _)))

/-- (+∨I.₂) -/
theorem orI2 (h : Deriv m Γ (⊹B)) : Deriv m Γ (⊹(A ⋎ B)) := by
  refine cut h (posNegI (sr1s (Δ := {⊹B}) (by sub_ctx)
    (strongSet_singleton (SFormula.strong_pos _)) ?_))
  exact strongRej (ax (by mem_ctx)) (posNegE (andE2 (hyp _ _)))

/-- (+∨E.), with starred case subderivations. -/
theorem orE (h : Deriv m Γ (⊹(A ⋎ B))) (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ)
    (hA : insert (⊹A) Δ ⊢° ⊹C) (hB : insert (⊹B) Δ ⊢° ⊹C) : Deriv m Γ (⊹C) := by
  refine cut h (sr2s (Δ := insert (⊹(A ⋎ B)) Δ) (Set.insert_subset_insert hΔ)
    (hs.insert (SFormula.strong_pos _)) ?_)
  have hsC : StrongSet (insert (⊟C) Δ) := hs.insert (SFormula.strong_neg _)
  have hnA : insert (⊟C) (insert (⊹(A ⋎ B)) Δ) ⊢° ⊟A :=
    sr1s (Δ := insert (⊟C) Δ) (by sub_ctx) hsC
      (strongRej (hA.weaken (by sub_ctx)) (ax (by mem_ctx)))
  have hnB : insert (⊟C) (insert (⊹(A ⋎ B)) Δ) ⊢° ⊟B :=
    sr1s (Δ := insert (⊟C) Δ) (by sub_ctx) hsC
      (strongRej (hB.weaken (by sub_ctx)) (ax (by mem_ctx)))
  exact strongRej (andI (posNegI hnA) (posNegI hnB)) (posNegE (ax (Or.inr (Or.inl rfl))))

/-- (+⊃I.), with a starred subderivation. -/
theorem impI (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (h : insert (⊹A) Δ ⊢° ⊹B) :
    Deriv m Γ (⊹(A ⇒ B)) := by
  refine posNegI (sr1s hΔ hs ?_)
  have hB : insert (⊹(A ⋏ ∼B)) Δ ⊢° ⊹B := cut (andE1 (hyp _ _)) (h.weaken (by sub_ctx))
  exact strongRej hB (posNegE (andE2 (hyp _ _)))

/-- (+⊃E.): modus ponens. -/
theorem impE (h₁ : Deriv m Γ (⊹(A ⇒ B))) (h₂ : Deriv m Γ (⊹A)) : Deriv m Γ (⊹B) := by
  refine trans (Δ := {⊹(A ⇒ B), ⊹A}) ?_ ?_
  · rintro ψ (rfl | rfl)
    exacts [h₁, h₂]
  · refine sr2s subset_rfl (strongSet_pair (SFormula.strong_pos _) (SFormula.strong_pos _)) ?_
    have hA : insert (⊟B) {⊹(A ⇒ B), ⊹A} ⊢° ⊹A := ax (Or.inr (Or.inr rfl))
    have hI : insert (⊟B) {⊹(A ⇒ B), ⊹A} ⊢° ⊹∼(A ⋏ ∼B) := ax (Or.inr (Or.inl rfl))
    exact strongRej (andI hA (posNegI (hyp _ _))) (posNegE hI)

/-- (Reductio): from `+(A ⊃ ¬A)` infer `+¬A`. -/
theorem reductio (h : Deriv m Γ (⊹(A ⇒ ∼A))) : Deriv m Γ (⊹∼A) := by
  refine cut h (emlReductio (Δ := {⊹(A ⇒ ∼A)}) (by sub_ctx)
    (strongSet_singleton (SFormula.strong_pos _)) ?_)
  exact strongRej (hyp _ _) (posNegE (impE (ax (by mem_ctx)) (hyp _ _)))

/-! ### Boolean connectives under `−` (Figure 3.3) -/

/-- (−∧I.₁) -/
theorem negAndI1 (h : Deriv m Γ (⊟A)) : Deriv m Γ (⊟(A ⋏ B)) := by
  refine cut h (sr1s (Δ := {⊟A}) (by sub_ctx)
    (strongSet_singleton (SFormula.strong_neg _)) ?_)
  exact strongRej (andE1 (hyp _ _)) (ax (by mem_ctx))

/-- (−∧I.₂) -/
theorem negAndI2 (h : Deriv m Γ (⊟B)) : Deriv m Γ (⊟(A ⋏ B)) := by
  refine cut h (sr1s (Δ := {⊟B}) (by sub_ctx)
    (strongSet_singleton (SFormula.strong_neg _)) ?_)
  exact strongRej (andE2 (hyp _ _)) (ax (by mem_ctx))

/-- (−∧E.), with starred case subderivations. -/
theorem negAndE (h : Deriv m Γ (⊟(A ⋏ B))) (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ)
    (hA : insert (⊟A) Δ ⊢° ⊹C) (hB : insert (⊟B) Δ ⊢° ⊹C) : Deriv m Γ (⊹C) := by
  refine cut h (sr2s (Δ := insert (⊟(A ⋏ B)) Δ) (Set.insert_subset_insert hΔ)
    (hs.insert (SFormula.strong_neg _)) ?_)
  have hsC : StrongSet (insert (⊟C) Δ) := hs.insert (SFormula.strong_neg _)
  have hpA : insert (⊟C) (insert (⊟(A ⋏ B)) Δ) ⊢° ⊹A :=
    sr2s (Δ := insert (⊟C) Δ) (by sub_ctx) hsC
      (strongRej (hA.weaken (by sub_ctx)) (ax (by mem_ctx)))
  have hpB : insert (⊟C) (insert (⊟(A ⋏ B)) Δ) ⊢° ⊹B :=
    sr2s (Δ := insert (⊟C) Δ) (by sub_ctx) hsC
      (strongRej (hB.weaken (by sub_ctx)) (ax (by mem_ctx)))
  exact strongRej (andI hpA hpB) (ax (by mem_ctx))

/-- (−∨I.) -/
theorem negOrI (h₁ : Deriv m Γ (⊟A)) (h₂ : Deriv m Γ (⊟B)) : Deriv m Γ (⊟(A ⋎ B)) :=
  negNegI (andI (posNegI h₁) (posNegI h₂))

/-- (−∨E.₁) -/
theorem negOrE1 (h : Deriv m Γ (⊟(A ⋎ B))) : Deriv m Γ (⊟A) := posNegE (andE1 (negNegE h))

/-- (−∨E.₂) -/
theorem negOrE2 (h : Deriv m Γ (⊟(A ⋎ B))) : Deriv m Γ (⊟B) := posNegE (andE2 (negNegE h))

/-- (−⊃I.) -/
theorem negImpI (h₁ : Deriv m Γ (⊹A)) (h₂ : Deriv m Γ (⊟B)) : Deriv m Γ (⊟(A ⇒ B)) :=
  negNegI (andI h₁ (posNegI h₂))

/-- (−⊃E.₁) -/
theorem negImpE1 (h : Deriv m Γ (⊟(A ⇒ B))) : Deriv m Γ (⊹A) := andE1 (negNegE h)

/-- (−⊃E.₂) -/
theorem negImpE2 (h : Deriv m Γ (⊟(A ⇒ B))) : Deriv m Γ (⊟B) := posNegE (andE2 (negNegE h))

/-! ### Boolean connectives under `⊖` (Figure 3.4)

The negation rules under `⊖` are the EML ones of p. 114, `Deriv.wrejNegI` and
`Deriv.wrejNegE`, which now pass between `⊖` and `⊕`. -/

/-- (⊖∧I.₁) -/
theorem wrejAndI1 (h : Deriv m Γ (⊖A)) : Deriv m Γ (⊖(A ⋏ B)) :=
  sr1 (weakRej (andE1 (hyp _ _)) (h.weaken_insert _))

/-- (⊖∧I.₂) -/
theorem wrejAndI2 (h : Deriv m Γ (⊖B)) : Deriv m Γ (⊖(A ⋏ B)) :=
  sr1 (weakRej (andE2 (hyp _ _)) (h.weaken_insert _))

/-- (⊖∧E.), with unrestricted case subderivations. -/
theorem wrejAndE (h : Deriv m Γ (⊖(A ⋏ B))) (hA : Deriv m (insert (⊖A) Γ) (⊹C))
    (hB : Deriv m (insert (⊖B) Γ) (⊹C)) : Deriv m Γ (⊹C) := by
  refine sr2 ?_
  have hpA : Deriv m (insert (⊖C) Γ) (⊹A) :=
    sr2 (weakRej (hA.weaken (by sub_ctx)) (ax (by mem_ctx)))
  have hpB : Deriv m (insert (⊖C) Γ) (⊹B) :=
    sr2 (weakRej (hB.weaken (by sub_ctx)) (ax (by mem_ctx)))
  exact weakRej (andI hpA hpB) (h.weaken_insert _)

/-- (⊖∨I.), with starred premisses. -/
theorem wrejOrI (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (hA : Δ ⊢° ⊖A) (hB : Δ ⊢° ⊖B) :
    Deriv m Γ (⊖(A ⋎ B)) :=
  (wrej_of_neg (negOrI (neg_of_wrej hs hA) (neg_of_wrej hs hB))).weaken hΔ

/-- (⊖∨E.₁) -/
theorem wrejOrE1 (h : Deriv m Γ (⊖(A ⋎ B))) : Deriv m Γ (⊖A) :=
  sr1 (weakRej (orI1 (hyp _ _)) (h.weaken_insert _))

/-- (⊖∨E.₂) -/
theorem wrejOrE2 (h : Deriv m Γ (⊖(A ⋎ B))) : Deriv m Γ (⊖B) :=
  sr1 (weakRej (orI2 (hyp _ _)) (h.weaken_insert _))

/-- (⊖⊃I.) -/
theorem wrejImpI (h₁ : Deriv m Γ (⊹A)) (h₂ : Deriv m Γ (⊖B)) : Deriv m Γ (⊖(A ⇒ B)) :=
  sr1 (weakRej (impE (hyp _ _) (h₁.weaken_insert _)) (h₂.weaken_insert _))

/-- (⊖⊃E.₁), with a starred premiss. -/
theorem wrejImpE1 (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (h : Δ ⊢° ⊖(A ⇒ B)) : Deriv m Γ (⊹A) :=
  sr2s hΔ hs (weakRej (posNegI (negAndI1 (hyp _ _))) (h.weaken_insert _))

/-- (⊖⊃E.₂) -/
theorem wrejImpE2 (h : Deriv m Γ (⊖(A ⇒ B))) : Deriv m Γ (⊖B) :=
  sr1 (weakRej (posNegI (negAndI2 (negNegI (hyp _ _)))) (h.weaken_insert _))

/-! ### Boolean connectives under `⊕` (Figure 4.5)

The negation rules under `⊕` are `Deriv.wassNegI` and `Deriv.wassNegE`. -/

/-- (⊕∧I.₁) -/
theorem wassAndI1 (h₁ : Deriv m Γ (⊹A)) (h₂ : Deriv m Γ (⊕B)) : Deriv m Γ (⊕(A ⋏ B)) := by
  refine sr4 (cut (h₁.weaken_insert _) (weakAss (h₂.weaken (by sub_ctx))
    (sr1s (Δ := {⊹A, ⊟(A ⋏ B)}) (by sub_ctx)
      (strongSet_pair (SFormula.strong_pos _) (SFormula.strong_neg _)) ?_)))
  have hA : insert (⊹B) {⊹A, ⊟(A ⋏ B)} ⊢° ⊹A := ax (Or.inr (Or.inl rfl))
  have hN : insert (⊹B) {⊹A, ⊟(A ⋏ B)} ⊢° ⊟(A ⋏ B) := ax (Or.inr (Or.inr rfl))
  exact strongRej (andI hA (hyp _ _)) hN

/-- (⊕∧I.₂) -/
theorem wassAndI2 (h₁ : Deriv m Γ (⊕A)) (h₂ : Deriv m Γ (⊹B)) : Deriv m Γ (⊕(A ⋏ B)) := by
  refine sr4 (cut (h₂.weaken_insert _) (weakAss (h₁.weaken (by sub_ctx))
    (sr1s (Δ := {⊹B, ⊟(A ⋏ B)}) (by sub_ctx)
      (strongSet_pair (SFormula.strong_pos _) (SFormula.strong_neg _)) ?_)))
  have hB : insert (⊹A) {⊹B, ⊟(A ⋏ B)} ⊢° ⊹B := ax (Or.inr (Or.inl rfl))
  have hN : insert (⊹A) {⊹B, ⊟(A ⋏ B)} ⊢° ⊟(A ⋏ B) := ax (Or.inr (Or.inr rfl))
  exact strongRej (andI (hyp _ _) hB) hN

/-- (⊕∧E.₁) -/
theorem wassAndE1 (h : Deriv m Γ (⊕(A ⋏ B))) : Deriv m Γ (⊕A) :=
  sr4 (weakAss (h.weaken_insert _) (negAndI1 (hyp _ _)))

/-- (⊕∧E.₂) -/
theorem wassAndE2 (h : Deriv m Γ (⊕(A ⋏ B))) : Deriv m Γ (⊕B) :=
  sr4 (weakAss (h.weaken_insert _) (negAndI2 (hyp _ _)))

/-- (⊕∨I.₁) -/
theorem wassOrI1 (h : Deriv m Γ (⊕A)) : Deriv m Γ (⊕(A ⋎ B)) :=
  sr4 (weakAss (h.weaken_insert _) (negOrE1 (hyp _ _)))

/-- (⊕∨I.₂) -/
theorem wassOrI2 (h : Deriv m Γ (⊕B)) : Deriv m Γ (⊕(A ⋎ B)) :=
  sr4 (weakAss (h.weaken_insert _) (negOrE2 (hyp _ _)))

/-- (⊕∨E.), with unrestricted case subderivations. -/
theorem wassOrE (h : Deriv m Γ (⊕(A ⋎ B))) (hA : Deriv m (insert (⊕A) Γ) (⊹C))
    (hB : Deriv m (insert (⊕B) Γ) (⊹C)) : Deriv m Γ (⊹C) := by
  refine sr2 (weakAss (h.weaken_insert _) (negOrI (sr3 ?_) (sr3 ?_)))
  · exact weakRej (hA.weaken (by sub_ctx)) (ax (by mem_ctx))
  · exact weakRej (hB.weaken (by sub_ctx)) (ax (by mem_ctx))

/-- (⊕⊃I.), with an unrestricted subderivation (p. 133). -/
theorem wassImpI (h : Deriv m (insert (⊹A) Γ) (⊕B)) : Deriv m Γ (⊕(A ⇒ B)) := by
  refine sr4 ?_
  have hA : Deriv m (insert (⊟(A ⇒ B)) Γ) (⊹A) := negImpE1 (hyp _ _)
  have hB : Deriv m (insert (⊟(A ⇒ B)) Γ) (⊟B) := negImpE2 (hyp _ _)
  exact weakAss (cut hA (h.weaken (by sub_ctx))) hB

/-- (⊕⊃E.) -/
theorem wassImpE (h₁ : Deriv m Γ (⊕(A ⇒ B))) (h₂ : Deriv m Γ (⊹A)) : Deriv m Γ (⊕B) :=
  sr4 (weakAss (h₁.weaken_insert _) (negImpI (h₂.weaken_insert _) (hyp _ _)))

/-! ### Rules for `◇` (Figure 4.6 and p. 115) -/

/-- (−◇I.) -/
theorem negDiaI (h : Γ ⊢ᵉ ⊟A) : Γ ⊢ᵉ ⊟◇A :=
  sr3 (weakAss (wassDiaE (hyp _ _)) (h.weaken_insert _))

/-- (−◇E.). Despite its name this is not one of the `◇`-eliminations excluded from starred
subderivations: it is derived from (+◇I.). -/
theorem negDiaE (h : Deriv m Γ (⊟◇A)) : Deriv m Γ (⊟A) :=
  sr3 (strongRej (posDiaI (hyp _ _)) (h.weaken_insert _))

/-- (⊖◇I.) -/
theorem wrejDiaI (h : Γ ⊢ᵉ ⊟A) : Γ ⊢ᵉ ⊖◇A :=
  sr1 (weakAss (posDiaE (hyp _ _)) (h.weaken_insert _))

/-- (⊖◇E.). Like (−◇E.), it is derived from (+◇I.) and may be used in starred
subderivations. -/
theorem wrejDiaE (h : Deriv m Γ (⊖◇A)) : Deriv m Γ (⊟A) :=
  sr3 (weakRej (posDiaI (hyp _ _)) (h.weaken_insert _))

/-- (+◇¬I.) -/
theorem posDiaNegI (h : Deriv m Γ (⊖A)) : Deriv m Γ (⊹◇∼A) := posDiaI (wassNegI h)

/-- (+◇¬E.) -/
theorem posDiaNegE (h : Γ ⊢ᵉ ⊹◇∼A) : Γ ⊢ᵉ ⊖A := wassNegE (posDiaE h)

/-- (−¬◇I.) -/
theorem negNegDiaI (h : Deriv m Γ (⊕A)) : Deriv m Γ (⊟∼◇A) := negNegI (posDiaI h)

/-- (−¬◇E.) -/
theorem negNegDiaE (h : Γ ⊢ᵉ ⊟∼◇A) : Γ ⊢ᵉ ⊕A := posDiaE (negNegE h)

/-! ### Rules for `□` (Figure 4.7)

(+□I.) and (+□E.) are `Deriv.boxI` and `Deriv.boxE`. -/

/-- (−□I.) -/
theorem negBoxI (h : Deriv m Γ (⊖A)) : Deriv m Γ (⊟□A) := by
  have h' : Deriv m Γ (⊟∼◇∼A) := negNegI (posDiaI (wassNegI h))
  exact h'

/-- (−□E.) -/
theorem negBoxE (h : Γ ⊢ᵉ ⊟□A) : Γ ⊢ᵉ ⊖A := by
  have h' : Γ ⊢ᵉ ⊟∼◇∼A := h
  exact wassNegE (posDiaE (negNegE h'))

/-- (⊕□I.) -/
theorem wassBoxI (h : Γ ⊢ᵉ ⊹A) : Γ ⊢ᵉ ⊕□A := wass_of_pos (boxI h)

/-- (⊕□E.) -/
theorem wassBoxE (h : Deriv m Γ (⊕□A)) : Deriv m Γ (⊹A) := by
  have h' : Deriv m Γ (⊕∼◇∼A) := h
  exact negNegE (wrejDiaE (wassNegE h'))

/-- (⊖□I.) -/
theorem wrejBoxI (h : Deriv m Γ (⊖A)) : Deriv m Γ (⊖□A) := by
  have h' : Deriv m Γ (⊖∼◇∼A) := wrejNegI (wassDiaI (wassNegI h))
  exact h'

/-- (⊖□E.) -/
theorem wrejBoxE (h : Γ ⊢ᵉ ⊖□A) : Γ ⊢ᵉ ⊖A := by
  have h' : Γ ⊢ᵉ ⊖∼◇∼A := h
  exact wassNegE (wassDiaE (wrejNegE h'))

end Deriv

/-! ### Which rules need a `◇`-elimination

Each rule above that is stated only for `⊢ᵉ` fails without (+◇E.) and (⊕◇E.). The
countermodels are weak models with a single point in which everything is deemed possible.
(+□I.) is covered by `boxI_needs_diaE`. -/

private theorem not_free_of_onePoint {Γ : Set (SFormula α)} {c : Concl α} (v : Valuation α)
    (hΓ : ∀ ψ ∈ Γ, WSat (fun _ : Formula α => True) (fun _ : Unit => v) ψ)
    (hc : ¬ WSat (fun _ : Formula α => True) (fun _ : Unit => v) c) : ¬ Γ ⊢° c :=
  fun h => hc (soundness_free h _ _ (fun _ _ => trivial) hΓ)

/-- (+◇E.) is not derivable from the other rules. -/
theorem posDiaE_not_free (p : α) : ¬ ({⊹◇(atom p)} ⊢° ⊕(atom p)) :=
  not_free_of_onePoint (fun _ => False) (by rintro ψ rfl; exact fun _ => trivial)
    (fun ⟨_, h⟩ => h)

/-- (⊕◇E.) is not derivable from the other rules. -/
theorem wassDiaE_not_free (p : α) : ¬ ({⊕◇(atom p)} ⊢° ⊕(atom p)) :=
  not_free_of_onePoint (fun _ => False) (by rintro ψ rfl; exact ⟨(), trivial⟩)
    (fun ⟨_, h⟩ => h)

/-- (−◇I.) needs a `◇`-elimination. -/
theorem negDiaI_needs_diaE (p : α) : ¬ ({⊟(atom p)} ⊢° ⊟◇(atom p)) :=
  not_free_of_onePoint (fun _ => False) (by rintro ψ rfl; exact fun _ h => h)
    (fun h => h () trivial)

/-- (⊖◇I.) needs a `◇`-elimination. -/
theorem wrejDiaI_needs_diaE (p : α) : ¬ ({⊟(atom p)} ⊢° ⊖◇(atom p)) :=
  not_free_of_onePoint (fun _ => False) (by rintro ψ rfl; exact fun _ h => h)
    (fun ⟨_, h⟩ => h trivial)

/-- (+◇¬E.) needs a `◇`-elimination. -/
theorem posDiaNegE_needs_diaE (p : α) : ¬ ({⊹◇∼(atom p)} ⊢° ⊖(atom p)) :=
  not_free_of_onePoint (fun _ => True) (by rintro ψ rfl; exact fun _ => trivial)
    (fun ⟨_, h⟩ => h trivial)

/-- (−¬◇E.) needs a `◇`-elimination. -/
theorem negNegDiaE_needs_diaE (p : α) : ¬ ({⊟∼◇(atom p)} ⊢° ⊕(atom p)) :=
  not_free_of_onePoint (fun _ => False) (by rintro ψ rfl; exact fun _ h => h trivial)
    (fun ⟨_, h⟩ => h)

/-- (−□E.) needs a `◇`-elimination. -/
theorem negBoxE_needs_diaE (p : α) : ¬ ({⊟□(atom p)} ⊢° ⊖(atom p)) :=
  not_free_of_onePoint (fun _ => True) (by rintro ψ rfl; exact fun _ h => h trivial)
    (fun ⟨_, h⟩ => h trivial)

/-- (⊕□I.) needs a `◇`-elimination. -/
theorem wassBoxI_needs_diaE (p : α) : ¬ ({⊹(atom p)} ⊢° ⊕□(atom p)) :=
  not_free_of_onePoint (fun _ => True) (by rintro ψ rfl; exact fun _ => trivial)
    (fun ⟨_, h⟩ => h trivial)

/-- (⊖□E.) needs a `◇`-elimination. -/
theorem wrejBoxE_needs_diaE (p : α) : ¬ ({⊖□(atom p)} ⊢° ⊖(atom p)) :=
  not_free_of_onePoint (fun _ => True) (by rintro ψ rfl; exact ⟨(), fun h => h trivial⟩)
    (fun ⟨_, h⟩ => h trivial)

/-! ### The star on (SA₁*) and (SA₂*) is needed -/

/-- Without the restriction on their subderivations, (SA₁*) and (SA₂*) would make the
consistent set `{⊕p, ⊖p}` absurd: `+p` and `−p` are each absurd given it. -/
theorem saStar_needs_star (p : α) :
    insert (⊹(atom p)) {⊕(atom p), ⊖(atom p)} ⊢ᵉ .bot ∧
      insert (⊟(atom p)) {⊕(atom p), ⊖(atom p)} ⊢ᵉ .bot ∧
      Consistent {⊕(atom p), ⊖(atom p)} := by
  refine ⟨Deriv.weakRej (Deriv.hyp _ _) (Deriv.ax (Or.inr (Or.inr rfl))),
    Deriv.weakAss (Deriv.ax (Or.inr (Or.inl rfl))) (Deriv.hyp _ _), fun h => ?_⟩
  refine soundness_universal h (fun (b : Bool) (_ : α) => b = true) ?_
  rintro ψ (rfl | rfl)
  · exact ⟨true, rfl⟩
  · exact ⟨false, Bool.false_ne_true⟩

end Multilateral.EML
