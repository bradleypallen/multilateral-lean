/-
Basic Multilateral Logic (BML): the natural deduction calculus and its structural
properties (weakening, finite support, cut).

Source: *Reasoning with Attitude*, §3.6 (p. 84) and Figures 3.1–3.3 (p. 90). The
primitive rules are the ones printed with bold labels there.
-/
import Multilateral.BML.Syntax

namespace Multilateral.BML

universe u

variable {α : Type u}

open Formula

/-- Derivability in BML, in sequent-style natural deduction: `Deriv Γ c` says that `c` is
derivable from premisses in `Γ`.

The book's starred subderivations ("no premisses signed with `⊖` were used to derive `⊥`")
are rendered by requiring the subderivation to live in a strong subcontext `Δ ⊆ Γ`. This
is the reading the book's own soundness proof uses (p. 94). -/
inductive Deriv : Set (SFormula α) → Concl α → Prop
  /-- A premiss may be used. -/
  | ax {Γ : Set (SFormula α)} {φ : SFormula α} : φ ∈ Γ → Deriv Γ φ
  /-- (Weak Rejection) -/
  | weakRej {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv Γ (⊹A) → Deriv Γ (⊖A) → Deriv Γ .bot
  /-- (SR₁): Smileian reductio for weak rejection. -/
  | sr1 {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv (insert (⊹A) Γ) .bot → Deriv Γ (⊖A)
  /-- (SR₂) -/
  | sr2 {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv (insert (⊖A) Γ) .bot → Deriv Γ (⊹A)
  /-- (Strong Rejection) -/
  | strongRej {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv Γ (⊹A) → Deriv Γ (⊟A) → Deriv Γ .bot
  /-- (SR₁*): Smileian reductio for strong rejection, restricted to subderivations
  that use no weakly rejected premisses. -/
  | sr1s {Γ Δ : Set (SFormula α)} {A : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv (insert (⊹A) Δ) .bot → Deriv Γ (⊟A)
  /-- (SR₂*) -/
  | sr2s {Γ Δ : Set (SFormula α)} {A : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv (insert (⊟A) Δ) .bot → Deriv Γ (⊹A)
  /-- (+¬I.) -/
  | posNegI {Γ : Set (SFormula α)} {A : Formula α} : Deriv Γ (⊟A) → Deriv Γ (⊹∼A)
  /-- (+¬E.) -/
  | posNegE {Γ : Set (SFormula α)} {A : Formula α} : Deriv Γ (⊹∼A) → Deriv Γ (⊟A)
  /-- (−¬I.) -/
  | negNegI {Γ : Set (SFormula α)} {A : Formula α} : Deriv Γ (⊹A) → Deriv Γ (⊟∼A)
  /-- (−¬E.) -/
  | negNegE {Γ : Set (SFormula α)} {A : Formula α} : Deriv Γ (⊟∼A) → Deriv Γ (⊹A)
  /-- (+∧I.) -/
  | andI {Γ : Set (SFormula α)} {A B : Formula α} :
      Deriv Γ (⊹A) → Deriv Γ (⊹B) → Deriv Γ (⊹(A ⋏ B))
  /-- (+∧E.₁) -/
  | andE1 {Γ : Set (SFormula α)} {A B : Formula α} : Deriv Γ (⊹(A ⋏ B)) → Deriv Γ (⊹A)
  /-- (+∧E.₂) -/
  | andE2 {Γ : Set (SFormula α)} {A B : Formula α} : Deriv Γ (⊹(A ⋏ B)) → Deriv Γ (⊹B)

@[inherit_doc] scoped infix:50 " ⊢ᵇ " => Deriv

/-- A set of signed sentences is BML-consistent if it does not derive absurdity. -/
def Consistent (Γ : Set (SFormula α)) : Prop := ¬ Γ ⊢ᵇ .bot

namespace Deriv

variable {Γ Γ' Δ : Set (SFormula α)} {A B : Formula α} {φ : SFormula α} {c : Concl α}

/-! ### Weakening and finite support -/

/-- Weakening. -/
theorem weaken (h : Γ ⊢ᵇ c) (hΓ : Γ ⊆ Γ') : Γ' ⊢ᵇ c := by
  induction h generalizing Γ' with
  | ax hφ => exact ax (hΓ hφ)
  | weakRej _ _ ih₁ ih₂ => exact weakRej (ih₁ hΓ) (ih₂ hΓ)
  | sr1 _ ih => exact sr1 (ih (Set.insert_subset_insert hΓ))
  | sr2 _ ih => exact sr2 (ih (Set.insert_subset_insert hΓ))
  | strongRej _ _ ih₁ ih₂ => exact strongRej (ih₁ hΓ) (ih₂ hΓ)
  | sr1s hΔ hs h _ => exact sr1s (hΔ.trans hΓ) hs h
  | sr2s hΔ hs h _ => exact sr2s (hΔ.trans hΓ) hs h
  | posNegI _ ih => exact posNegI (ih hΓ)
  | posNegE _ ih => exact posNegE (ih hΓ)
  | negNegI _ ih => exact negNegI (ih hΓ)
  | negNegE _ ih => exact negNegE (ih hΓ)
  | andI _ _ ih₁ ih₂ => exact andI (ih₁ hΓ) (ih₂ hΓ)
  | andE1 _ ih => exact andE1 (ih hΓ)
  | andE2 _ ih => exact andE2 (ih hΓ)

/-- Weakening by one premiss. -/
theorem weaken_insert (h : Γ ⊢ᵇ c) (φ : SFormula α) : insert φ Γ ⊢ᵇ c :=
  h.weaken (Set.subset_insert φ Γ)

/-- The first premiss of a context is derivable. -/
theorem hyp (φ : SFormula α) (Γ : Set (SFormula α)) : insert φ Γ ⊢ᵇ φ :=
  ax (Set.mem_insert φ Γ)

/-- Derivations are finite: only finitely many premisses are used. -/
theorem finite_support (h : Γ ⊢ᵇ c) : ∃ Δ ⊆ Γ, Δ.Finite ∧ Δ ⊢ᵇ c := by
  -- Discharging an assumption `ψ`: remove it from the finite support.
  have discharge : ∀ {Γ Δ : Set (SFormula α)} {ψ : SFormula α}, Δ ⊆ insert ψ Γ → Δ.Finite →
      Δ \ {ψ} ⊆ Γ ∧ (Δ \ {ψ}).Finite ∧ Δ ⊆ insert ψ (Δ \ {ψ}) := by
    intro Γ Δ ψ hΔ hfin
    refine ⟨?_, hfin.subset Set.sdiff_subset, ?_⟩
    · rintro χ ⟨hχ, hne⟩
      rcases hΔ hχ with rfl | h
      · exact absurd rfl hne
      · exact h
    · intro χ hχ
      by_cases hχψ : χ = ψ
      · exact Or.inl hχψ
      · exact Or.inr ⟨hχ, hχψ⟩
  -- Two-premiss rules: take the union of the supports.
  have union : ∀ {Γ Δ₁ Δ₂ : Set (SFormula α)}, Δ₁ ⊆ Γ → Δ₁.Finite → Δ₂ ⊆ Γ → Δ₂.Finite →
      Δ₁ ∪ Δ₂ ⊆ Γ ∧ (Δ₁ ∪ Δ₂).Finite := fun h₁ f₁ h₂ f₂ => ⟨Set.union_subset h₁ h₂, f₁.union f₂⟩
  induction h with
  | @ax Γ φ hφ =>
    exact ⟨{φ}, Set.singleton_subset_iff.mpr hφ, Set.finite_singleton φ, ax rfl⟩
  | weakRej _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, f₁, d₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, f₂, d₂⟩ := ih₂
    obtain ⟨hsub, hfin⟩ := union h₁ f₁ h₂ f₂
    exact ⟨_, hsub, hfin,
      weakRej (d₁.weaken Set.subset_union_left) (d₂.weaken Set.subset_union_right)⟩
  | sr1 _ ih =>
    obtain ⟨Δ, hΔ, fΔ, d⟩ := ih
    obtain ⟨hsub, hfin, hback⟩ := discharge hΔ fΔ
    exact ⟨_, hsub, hfin, sr1 (d.weaken hback)⟩
  | sr2 _ ih =>
    obtain ⟨Δ, hΔ, fΔ, d⟩ := ih
    obtain ⟨hsub, hfin, hback⟩ := discharge hΔ fΔ
    exact ⟨_, hsub, hfin, sr2 (d.weaken hback)⟩
  | strongRej _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, f₁, d₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, f₂, d₂⟩ := ih₂
    obtain ⟨hsub, hfin⟩ := union h₁ f₁ h₂ f₂
    exact ⟨_, hsub, hfin,
      strongRej (d₁.weaken Set.subset_union_left) (d₂.weaken Set.subset_union_right)⟩
  | sr1s hΔΓ hs _ ih =>
    obtain ⟨Δ, hΔ, fΔ, d⟩ := ih
    obtain ⟨hsub, hfin, hback⟩ := discharge hΔ fΔ
    exact ⟨_, hsub.trans hΔΓ, hfin, sr1s subset_rfl (hs.mono hsub) (d.weaken hback)⟩
  | sr2s hΔΓ hs _ ih =>
    obtain ⟨Δ, hΔ, fΔ, d⟩ := ih
    obtain ⟨hsub, hfin, hback⟩ := discharge hΔ fΔ
    exact ⟨_, hsub.trans hΔΓ, hfin, sr2s subset_rfl (hs.mono hsub) (d.weaken hback)⟩
  | posNegI _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, posNegI d⟩
  | posNegE _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, posNegE d⟩
  | negNegI _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, negNegI d⟩
  | negNegE _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, negNegE d⟩
  | andI _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, f₁, d₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, f₂, d₂⟩ := ih₂
    obtain ⟨hsub, hfin⟩ := union h₁ f₁ h₂ f₂
    exact ⟨_, hsub, hfin,
      andI (d₁.weaken Set.subset_union_left) (d₂.weaken Set.subset_union_right)⟩
  | andE1 _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, andE1 d⟩
  | andE2 _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, andE2 d⟩

/-! ### Explosion -/

/-- From absurdity, any signed sentence follows. -/
theorem explosion (h : Γ ⊢ᵇ .bot) (φ : SFormula α) : Γ ⊢ᵇ φ := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact sr2 (h.weaken_insert _)
  | neg => exact posNegE (sr2 (h.weaken_insert _))
  | wrej => exact sr1 (h.weaken_insert _)

/-- From absurdity, anything follows. -/
theorem exFalso (h : Γ ⊢ᵇ .bot) (c : Concl α) : Γ ⊢ᵇ c := by
  cases c with
  | bot => exact h
  | sf φ => exact h.explosion φ

/-! ### Cut

Derivations cannot simply be plugged into one another: substituting a derivation that
uses a weakly rejected premiss for a strong assumption of a starred subderivation breaks
the restriction on that subderivation. Cut is nevertheless admissible. -/

/-- Cut into absurdity on an asserted sentence. -/
theorem cut_pos_bot (h₁ : Γ ⊢ᵇ ⊹A) (h₂ : insert (⊹A) Γ ⊢ᵇ .bot) : Γ ⊢ᵇ .bot :=
  weakRej h₁ (sr1 h₂)

/-- Cut into absurdity on a weakly rejected sentence. -/
theorem cut_wrej_bot (h₁ : Γ ⊢ᵇ ⊖A) (h₂ : insert (⊖A) Γ ⊢ᵇ .bot) : Γ ⊢ᵇ .bot :=
  weakRej (sr2 h₂) h₁

/-- Cut into absurdity on a strongly rejected sentence, in a strong context. -/
theorem cut_neg_bot_of_strong (hΓ : StrongSet Γ) (h₁ : Γ ⊢ᵇ ⊟A)
    (h₂ : insert (⊟A) Γ ⊢ᵇ .bot) : Γ ⊢ᵇ .bot :=
  strongRej (sr2s subset_rfl hΓ h₂) h₁

/-- If a cut formula can be cut into absurdity in every context, it can be cut into any
conclusion. -/
private theorem cut_of_cut_bot {φ : SFormula α}
    (hbot : ∀ {Γ : Set (SFormula α)}, Γ ⊢ᵇ φ → insert φ Γ ⊢ᵇ .bot → Γ ⊢ᵇ .bot)
    (h₁ : Γ ⊢ᵇ φ) (h₂ : insert φ Γ ⊢ᵇ c) : Γ ⊢ᵇ c := by
  -- Cut into an asserted or weakly rejected conclusion, via (SR₂) and (SR₁).
  have pos : ∀ {B : Formula α}, insert φ Γ ⊢ᵇ ⊹B → Γ ⊢ᵇ ⊹B := by
    intro B h
    refine sr2 (hbot (h₁.weaken_insert _) ?_)
    rw [Set.insert_comm]
    exact weakRej (h.weaken_insert _) (hyp _ _)
  cases c with
  | bot => exact hbot h₁ h₂
  | sf ψ =>
    obtain ⟨s, B⟩ := ψ
    cases s with
    | pos => exact pos h₂
    | neg => exact posNegE (pos (posNegI h₂))
    | wrej =>
      refine sr1 (hbot (h₁.weaken_insert _) ?_)
      rw [Set.insert_comm]
      exact weakRej (hyp _ _) (h₂.weaken_insert _)

/-- Cut on an asserted sentence. -/
theorem cut_pos (h₁ : Γ ⊢ᵇ ⊹A) (h₂ : insert (⊹A) Γ ⊢ᵇ c) : Γ ⊢ᵇ c :=
  cut_of_cut_bot cut_pos_bot h₁ h₂

/-- Cut on a weakly rejected sentence. -/
theorem cut_wrej (h₁ : Γ ⊢ᵇ ⊖A) (h₂ : insert (⊖A) Γ ⊢ᵇ c) : Γ ⊢ᵇ c :=
  cut_of_cut_bot cut_wrej_bot h₁ h₂

/-- A strongly rejected premiss `−A` may be replaced by the asserted premiss `+¬A`. This
is where the restriction on starred subderivations has to be respected: a starred
subderivation that uses `−A` is rewritten to one that uses `+¬A`, which is again strong. -/
theorem neg_hyp_to_posNeg (h : Γ' ⊢ᵇ c) (hΓ : Γ' ⊆ insert (⊟A) Γ) :
    insert (⊹∼A) Γ ⊢ᵇ c := by
  -- Inside a strong context extended by `+¬A`, a derivation from `−A` can be replayed.
  have starred : ∀ {Γ Δ : Set (SFormula α)} {ψ : SFormula α}, StrongSet Δ → ψ.Strong →
      Δ ⊆ insert (⊟A) Γ → insert ψ Δ ⊢ᵇ .bot →
      ∃ Δ' ⊆ insert (⊹∼A) Γ, StrongSet Δ' ∧ insert ψ Δ' ⊢ᵇ .bot := by
    intro Γ Δ ψ hs hψ hΔ d
    refine ⟨insert (⊹∼A) (Δ \ {⊟A}), ?_, ?_, ?_⟩
    · apply Set.insert_subset_insert
      rintro χ ⟨hχ, hne⟩
      rcases hΔ hχ with rfl | h
      · exact absurd rfl hne
      · exact h
    · exact (hs.mono Set.sdiff_subset).insert (SFormula.strong_pos _)
    · have hs' : StrongSet (insert ψ (insert (⊹∼A) (Δ \ {⊟A}))) :=
        ((hs.mono Set.sdiff_subset).insert (SFormula.strong_pos _)).insert hψ
      refine cut_neg_bot_of_strong hs' (posNegE (ax (Or.inr (Or.inl rfl)))) (d.weaken ?_)
      rintro χ (rfl | hχ)
      · exact Or.inr (Or.inl rfl)
      · by_cases hχA : χ = ⊟A
        · exact Or.inl hχA
        · exact Or.inr (Or.inr (Or.inr ⟨hχ, hχA⟩))
  induction h generalizing Γ with
  | ax hφ =>
    rcases hΓ hφ with rfl | h
    · exact posNegE (hyp _ _)
    · exact ax (Or.inr h)
  | weakRej _ _ ih₁ ih₂ => exact weakRej (ih₁ hΓ) (ih₂ hΓ)
  | @sr1 _ B _ ih =>
    refine sr1 ?_
    rw [Set.insert_comm]
    refine ih ?_
    rw [Set.insert_comm]
    exact Set.insert_subset_insert hΓ
  | @sr2 _ B _ ih =>
    refine sr2 ?_
    rw [Set.insert_comm]
    refine ih ?_
    rw [Set.insert_comm]
    exact Set.insert_subset_insert hΓ
  | strongRej _ _ ih₁ ih₂ => exact strongRej (ih₁ hΓ) (ih₂ hΓ)
  | sr1s hΔ hs d _ =>
    obtain ⟨Δ', hΔ', hs', d'⟩ := starred hs (SFormula.strong_pos _) (hΔ.trans hΓ) d
    exact sr1s hΔ' hs' d'
  | sr2s hΔ hs d _ =>
    obtain ⟨Δ', hΔ', hs', d'⟩ := starred hs (SFormula.strong_neg _) (hΔ.trans hΓ) d
    exact sr2s hΔ' hs' d'
  | posNegI _ ih => exact posNegI (ih hΓ)
  | posNegE _ ih => exact posNegE (ih hΓ)
  | negNegI _ ih => exact negNegI (ih hΓ)
  | negNegE _ ih => exact negNegE (ih hΓ)
  | andI _ _ ih₁ ih₂ => exact andI (ih₁ hΓ) (ih₂ hΓ)
  | andE1 _ ih => exact andE1 (ih hΓ)
  | andE2 _ ih => exact andE2 (ih hΓ)

/-- Cut on a strongly rejected sentence. -/
theorem cut_neg (h₁ : Γ ⊢ᵇ ⊟A) (h₂ : insert (⊟A) Γ ⊢ᵇ c) : Γ ⊢ᵇ c :=
  cut_pos (posNegI h₁) (neg_hyp_to_posNeg h₂ subset_rfl)

/-- **Cut**: a derivable signed sentence may be used as an additional premiss. -/
theorem cut (h₁ : Γ ⊢ᵇ φ) (h₂ : insert φ Γ ⊢ᵇ c) : Γ ⊢ᵇ c := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact cut_pos h₁ h₂
  | neg => exact cut_neg h₁ h₂
  | wrej => exact cut_wrej h₁ h₂

/-- **Transitivity**: if everything in `Δ` is derivable from `Γ`, then so is everything
derivable from `Δ`. -/
theorem trans (h₁ : ∀ ψ ∈ Δ, Γ ⊢ᵇ ψ) (h₂ : Δ ⊢ᵇ c) : Γ ⊢ᵇ c := by
  obtain ⟨Δ₀, hΔ₀, hfin, d⟩ := h₂.finite_support
  suffices key : ∀ Γ' : Set (SFormula α), Γ ⊆ Γ' → Δ₀ ∪ Γ' ⊢ᵇ c → Γ' ⊢ᵇ c from
    key Γ subset_rfl (d.weaken Set.subset_union_left)
  clear d
  induction Δ₀, hfin using Set.Finite.induction_on with
  | empty => intro Γ' _ d; simpa using d
  | @insert ψ S _ _ ih =>
    intro Γ' hΓ' d
    have hψ : Γ' ⊢ᵇ ψ := (h₁ ψ (hΔ₀ (Set.mem_insert ψ S))).weaken hΓ'
    refine cut hψ (ih ((Set.subset_insert ψ S).trans hΔ₀) (insert ψ Γ')
      (hΓ'.trans (Set.subset_insert ψ Γ')) (d.weaken ?_))
    rintro χ (hχ | hχ)
    · rcases hχ with rfl | hχ
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hχ
    · exact Or.inr (Or.inr hχ)

end Deriv

end Multilateral.BML
