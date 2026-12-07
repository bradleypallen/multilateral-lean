/-
Epistemic Multilateral Logic (EML): the natural deduction calculus.

Source: *Reasoning with Attitude*, Figure 4.3 (p. 121).
-/
import Multilateral.EML.Syntax

namespace Multilateral.EML

universe u

variable {α : Type u}

open Formula

/-- Which rules a derivation may use. -/
inductive Mode : Type
  /-- All rules of EML. -/
  | full
  /-- All rules except the `◇`-eliminations (+◇E.) and (⊕◇E.). -/
  | free
  deriving DecidableEq

/-- Derivability in EML: `Deriv m Γ c` says that `c` is derivable from premisses in `Γ`
using the rules allowed in mode `m`.

The book's starred subderivations use "neither premisses signed with `⊖` or `⊕` nor
`◇`-Elimination rules" (Figure 4.3). The first condition is rendered by a strong
subcontext `Δ ⊆ Γ`, the second by requiring the subderivation to be in mode `free`. -/
inductive Deriv : Mode → Set (SFormula α) → Concl α → Prop
  /-- A premiss may be used. -/
  | ax {m : Mode} {Γ : Set (SFormula α)} {φ : SFormula α} : φ ∈ Γ → Deriv m Γ φ
  /-- (Strong Rejection) -/
  | strongRej {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m Γ (⊹A) → Deriv m Γ (⊟A) → Deriv m Γ .bot
  /-- (SR₁*) -/
  | sr1s {m : Mode} {Γ Δ : Set (SFormula α)} {A : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv .free (insert (⊹A) Δ) .bot → Deriv m Γ (⊟A)
  /-- (SR₂*) -/
  | sr2s {m : Mode} {Γ Δ : Set (SFormula α)} {A : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv .free (insert (⊟A) Δ) .bot → Deriv m Γ (⊹A)
  /-- (Weak Rejection) -/
  | weakRej {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m Γ (⊹A) → Deriv m Γ (⊖A) → Deriv m Γ .bot
  /-- (SR₁) -/
  | sr1 {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m (insert (⊹A) Γ) .bot → Deriv m Γ (⊖A)
  /-- (SR₂) -/
  | sr2 {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m (insert (⊖A) Γ) .bot → Deriv m Γ (⊹A)
  /-- (Weak Assertion) -/
  | weakAss {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m Γ (⊕A) → Deriv m Γ (⊟A) → Deriv m Γ .bot
  /-- (SR₃) -/
  | sr3 {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m (insert (⊕A) Γ) .bot → Deriv m Γ (⊟A)
  /-- (SR₄) -/
  | sr4 {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m (insert (⊟A) Γ) .bot → Deriv m Γ (⊕A)
  /-- (+◇I.) -/
  | posDiaI {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m Γ (⊕A) → Deriv m Γ (⊹◇A)
  /-- (+◇E.): a `◇`-elimination, not available in mode `free`. -/
  | posDiaE {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv .full Γ (⊹◇A) → Deriv .full Γ (⊕A)
  /-- (⊕◇I.) -/
  | wassDiaI {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m Γ (⊕A) → Deriv m Γ (⊕◇A)
  /-- (⊕◇E.): a `◇`-elimination, not available in mode `free`. -/
  | wassDiaE {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv .full Γ (⊕◇A) → Deriv .full Γ (⊕A)
  /-- (−¬I.) -/
  | negNegI {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m Γ (⊹A) → Deriv m Γ (⊟∼A)
  /-- (−¬E.) -/
  | negNegE {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m Γ (⊟∼A) → Deriv m Γ (⊹A)
  /-- (+¬I.) -/
  | posNegI {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m Γ (⊟A) → Deriv m Γ (⊹∼A)
  /-- (+¬E.) -/
  | posNegE {m : Mode} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv m Γ (⊹∼A) → Deriv m Γ (⊟A)
  /-- (+∧I.) -/
  | andI {m : Mode} {Γ : Set (SFormula α)} {A B : Formula α} :
      Deriv m Γ (⊹A) → Deriv m Γ (⊹B) → Deriv m Γ (⊹(A ⋏ B))
  /-- (+∧E.₁) -/
  | andE1 {m : Mode} {Γ : Set (SFormula α)} {A B : Formula α} :
      Deriv m Γ (⊹(A ⋏ B)) → Deriv m Γ (⊹A)
  /-- (+∧E.₂) -/
  | andE2 {m : Mode} {Γ : Set (SFormula α)} {A B : Formula α} :
      Deriv m Γ (⊹(A ⋏ B)) → Deriv m Γ (⊹B)

/-- Derivability in EML. -/
scoped notation:50 Γ:51 " ⊢ᵉ " c:51 => Deriv Mode.full Γ c
/-- Derivability in EML without `◇`-elimination rules. -/
scoped notation:50 Γ:51 " ⊢° " c:51 => Deriv Mode.free Γ c

/-- A set of signed sentences is EML-consistent if it does not derive absurdity. -/
def Consistent (Γ : Set (SFormula α)) : Prop := ¬ Γ ⊢ᵉ .bot

namespace Deriv

variable {m : Mode} {Γ Γ' Δ : Set (SFormula α)} {A B : Formula α} {φ : SFormula α}
  {c : Concl α}

/-- Weakening. -/
theorem weaken (h : Deriv m Γ c) (hΓ : Γ ⊆ Γ') : Deriv m Γ' c := by
  induction h generalizing Γ' with
  | ax hφ => exact ax (hΓ hφ)
  | strongRej _ _ ih₁ ih₂ => exact strongRej (ih₁ hΓ) (ih₂ hΓ)
  | sr1s hΔ hs h _ => exact sr1s (hΔ.trans hΓ) hs h
  | sr2s hΔ hs h _ => exact sr2s (hΔ.trans hΓ) hs h
  | weakRej _ _ ih₁ ih₂ => exact weakRej (ih₁ hΓ) (ih₂ hΓ)
  | sr1 _ ih => exact sr1 (ih (Set.insert_subset_insert hΓ))
  | sr2 _ ih => exact sr2 (ih (Set.insert_subset_insert hΓ))
  | weakAss _ _ ih₁ ih₂ => exact weakAss (ih₁ hΓ) (ih₂ hΓ)
  | sr3 _ ih => exact sr3 (ih (Set.insert_subset_insert hΓ))
  | sr4 _ ih => exact sr4 (ih (Set.insert_subset_insert hΓ))
  | posDiaI _ ih => exact posDiaI (ih hΓ)
  | posDiaE _ ih => exact posDiaE (ih hΓ)
  | wassDiaI _ ih => exact wassDiaI (ih hΓ)
  | wassDiaE _ ih => exact wassDiaE (ih hΓ)
  | negNegI _ ih => exact negNegI (ih hΓ)
  | negNegE _ ih => exact negNegE (ih hΓ)
  | posNegI _ ih => exact posNegI (ih hΓ)
  | posNegE _ ih => exact posNegE (ih hΓ)
  | andI _ _ ih₁ ih₂ => exact andI (ih₁ hΓ) (ih₂ hΓ)
  | andE1 _ ih => exact andE1 (ih hΓ)
  | andE2 _ ih => exact andE2 (ih hΓ)

/-- Weakening by one premiss. -/
theorem weaken_insert (h : Deriv m Γ c) (φ : SFormula α) : Deriv m (insert φ Γ) c :=
  h.weaken (Set.subset_insert φ Γ)

/-- The first premiss of a context is derivable. -/
theorem hyp (φ : SFormula α) (Γ : Set (SFormula α)) : Deriv m (insert φ Γ) φ :=
  ax (Set.mem_insert φ Γ)

private theorem lift {m₀ : Mode} (h : Deriv m₀ Γ c) (hm : m₀ = .free) : Deriv m Γ c := by
  induction h with
  | ax hφ => exact ax hφ
  | strongRej _ _ ih₁ ih₂ => exact strongRej (ih₁ hm) (ih₂ hm)
  | sr1s hΔ hs h _ => exact sr1s hΔ hs h
  | sr2s hΔ hs h _ => exact sr2s hΔ hs h
  | weakRej _ _ ih₁ ih₂ => exact weakRej (ih₁ hm) (ih₂ hm)
  | sr1 _ ih => exact sr1 (ih hm)
  | sr2 _ ih => exact sr2 (ih hm)
  | weakAss _ _ ih₁ ih₂ => exact weakAss (ih₁ hm) (ih₂ hm)
  | sr3 _ ih => exact sr3 (ih hm)
  | sr4 _ ih => exact sr4 (ih hm)
  | posDiaI _ ih => exact posDiaI (ih hm)
  | posDiaE _ _ => cases hm
  | wassDiaI _ ih => exact wassDiaI (ih hm)
  | wassDiaE _ _ => cases hm
  | negNegI _ ih => exact negNegI (ih hm)
  | negNegE _ ih => exact negNegE (ih hm)
  | posNegI _ ih => exact posNegI (ih hm)
  | posNegE _ ih => exact posNegE (ih hm)
  | andI _ _ ih₁ ih₂ => exact andI (ih₁ hm) (ih₂ hm)
  | andE1 _ ih => exact andE1 (ih hm)
  | andE2 _ ih => exact andE2 (ih hm)

/-- A derivation without `◇`-eliminations is a derivation in any mode. -/
theorem ofFree (h : Γ ⊢° c) : Deriv m Γ c := lift h rfl

/-! ### Finite support and cut into absurdity -/

/-- Derivations are finite: only finitely many premisses are used. -/
theorem finite_support (h : Deriv m Γ c) : ∃ Δ ⊆ Γ, Δ.Finite ∧ Deriv m Δ c := by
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
  induction h with
  | ax hφ => exact ⟨{_}, Set.singleton_subset_iff.mpr hφ, Set.finite_singleton _, ax rfl⟩
  | strongRej _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, f₁, d₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, f₂, d₂⟩ := ih₂
    exact ⟨_, Set.union_subset h₁ h₂, f₁.union f₂,
      strongRej (d₁.weaken Set.subset_union_left) (d₂.weaken Set.subset_union_right)⟩
  | sr1s hΔΓ hs _ ih =>
    obtain ⟨Δ, hΔ, fΔ, d⟩ := ih
    obtain ⟨hsub, hfin, hback⟩ := discharge hΔ fΔ
    exact ⟨_, hsub.trans hΔΓ, hfin, sr1s subset_rfl (hs.mono hsub) (d.weaken hback)⟩
  | sr2s hΔΓ hs _ ih =>
    obtain ⟨Δ, hΔ, fΔ, d⟩ := ih
    obtain ⟨hsub, hfin, hback⟩ := discharge hΔ fΔ
    exact ⟨_, hsub.trans hΔΓ, hfin, sr2s subset_rfl (hs.mono hsub) (d.weaken hback)⟩
  | weakRej _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, f₁, d₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, f₂, d₂⟩ := ih₂
    exact ⟨_, Set.union_subset h₁ h₂, f₁.union f₂,
      weakRej (d₁.weaken Set.subset_union_left) (d₂.weaken Set.subset_union_right)⟩
  | sr1 _ ih =>
    obtain ⟨Δ, hΔ, fΔ, d⟩ := ih
    obtain ⟨hsub, hfin, hback⟩ := discharge hΔ fΔ
    exact ⟨_, hsub, hfin, sr1 (d.weaken hback)⟩
  | sr2 _ ih =>
    obtain ⟨Δ, hΔ, fΔ, d⟩ := ih
    obtain ⟨hsub, hfin, hback⟩ := discharge hΔ fΔ
    exact ⟨_, hsub, hfin, sr2 (d.weaken hback)⟩
  | weakAss _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, f₁, d₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, f₂, d₂⟩ := ih₂
    exact ⟨_, Set.union_subset h₁ h₂, f₁.union f₂,
      weakAss (d₁.weaken Set.subset_union_left) (d₂.weaken Set.subset_union_right)⟩
  | sr3 _ ih =>
    obtain ⟨Δ, hΔ, fΔ, d⟩ := ih
    obtain ⟨hsub, hfin, hback⟩ := discharge hΔ fΔ
    exact ⟨_, hsub, hfin, sr3 (d.weaken hback)⟩
  | sr4 _ ih =>
    obtain ⟨Δ, hΔ, fΔ, d⟩ := ih
    obtain ⟨hsub, hfin, hback⟩ := discharge hΔ fΔ
    exact ⟨_, hsub, hfin, sr4 (d.weaken hback)⟩
  | posDiaI _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, posDiaI d⟩
  | posDiaE _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, posDiaE d⟩
  | wassDiaI _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, wassDiaI d⟩
  | wassDiaE _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, wassDiaE d⟩
  | negNegI _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, negNegI d⟩
  | negNegE _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, negNegE d⟩
  | posNegI _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, posNegI d⟩
  | posNegE _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, posNegE d⟩
  | andI _ _ ih₁ ih₂ =>
    obtain ⟨Δ₁, h₁, f₁, d₁⟩ := ih₁
    obtain ⟨Δ₂, h₂, f₂, d₂⟩ := ih₂
    exact ⟨_, Set.union_subset h₁ h₂, f₁.union f₂,
      andI (d₁.weaken Set.subset_union_left) (d₂.weaken Set.subset_union_right)⟩
  | andE1 _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, andE1 d⟩
  | andE2 _ ih => obtain ⟨Δ, hΔ, fΔ, d⟩ := ih; exact ⟨Δ, hΔ, fΔ, andE2 d⟩

/-- Cut into absurdity. With all four force markers each sign has a contradictory, so
this needs no induction: it is immediate from the coordination principles. -/
theorem cut_bot (h₁ : Deriv m Γ φ) (h₂ : Deriv m (insert φ Γ) .bot) : Deriv m Γ .bot := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact weakRej h₁ (sr1 h₂)
  | neg => exact weakAss (sr4 h₂) h₁
  | wrej => exact weakRej (sr2 h₂) h₁
  | wass => exact weakAss h₁ (sr3 h₂)

end Deriv

end Multilateral.EML
