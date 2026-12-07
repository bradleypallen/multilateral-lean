/-
Basic Multilateral Logic (BML): completeness.

Source: *Reasoning with Attitude*, Lemmas 3.8.4–3.8.5 and Theorem 3.8.3, pp. 95–96. (The
statement of Theorem 3.8.3 printed there has `⊢` and `⊨` the wrong way round.)

The book obtains Lemma 3.8.4 from Theorem 3.6.1 and the completeness of classical
propositional logic. Here the order is reversed: a Lindenbaum construction on strong sets
gives the lemma directly, and Theorem 3.6.1 then follows (see `Classicality.lean`).
-/
import Multilateral.BML.Soundness

namespace Multilateral.BML

universe u

variable {α : Type u}

open Formula PointedModel

/-! ### Maximal strong consistent sets -/

/-- The strong, consistent sets of signed sentences. -/
def strongConsistent (α : Type u) : Set (Set (SFormula α)) :=
  {M | StrongSet M ∧ Consistent M}

/-- Lindenbaum's lemma for strong sets. -/
theorem exists_maximal_strongConsistent {Δ : Set (SFormula α)} (hs : StrongSet Δ)
    (hc : Consistent Δ) : ∃ M, Δ ⊆ M ∧ Maximal (· ∈ strongConsistent α) M := by
  refine zorn_subset_nonempty (strongConsistent α) ?_ Δ ⟨hs, hc⟩
  intro c hcS hchain hne
  refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
  · rintro φ ⟨M, hM, hφ⟩
    exact (hcS hM).1 φ hφ
  · intro hbot
    obtain ⟨Δ₀, hΔ₀, hfin, d⟩ := hbot.finite_support
    obtain ⟨M, hM, hsub⟩ :=
      DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hne hchain.directedOn hfin hΔ₀
    exact (hcS hM).2 (d.weaken hsub)

section Maximal

variable {M : Set (SFormula α)}

/-- A maximal strong consistent set contains the strong sentences it derives. -/
theorem mem_of_deriv (hM : Maximal (· ∈ strongConsistent α) M) {φ : SFormula α}
    (hφ : φ.Strong) (h : M ⊢ᵇ φ) : φ ∈ M :=
  hM.2 (y := insert φ M) ⟨hM.1.1.insert hφ, fun hbot => hM.1.2 (Deriv.cut h hbot)⟩
    (Set.subset_insert φ M) (Set.mem_insert φ M)

/-- A maximal strong consistent set decides every sentence. -/
theorem pos_or_neg_mem (hM : Maximal (· ∈ strongConsistent α) M) (A : Formula α) :
    ⊹A ∈ M ∨ ⊟A ∈ M := by
  by_cases h : ⊹A ∈ M
  · exact Or.inl h
  · refine Or.inr (mem_of_deriv hM (SFormula.strong_neg A) (Deriv.sr1s subset_rfl hM.1.1 ?_))
    by_contra hcons
    exact h (hM.2 (y := insert (⊹A) M) ⟨hM.1.1.insert (SFormula.strong_pos A), hcons⟩
      (Set.subset_insert _ _) (Set.mem_insert _ _))

theorem not_pos_and_neg_mem (hM : Maximal (· ∈ strongConsistent α) M) (A : Formula α)
    (h₁ : ⊹A ∈ M) (h₂ : ⊟A ∈ M) : False :=
  hM.1.2 (Deriv.strongRej (Deriv.ax h₁) (Deriv.ax h₂))

/-- The valuation read off a set of signed sentences: an atom is true if it is asserted. -/
def canonicalValuation (M : Set (SFormula α)) : Valuation α := fun p => ⊹(atom p) ∈ M

/-- Truth lemma: in the canonical valuation of a maximal strong consistent set, exactly
the asserted sentences are true. -/
theorem truth_lemma (hM : Maximal (· ∈ strongConsistent α) M) (A : Formula α) :
    A.eval (canonicalValuation M) ↔ ⊹A ∈ M := by
  induction A with
  | atom p => exact Iff.rfl
  | neg A ih =>
    rw [eval_neg, ih]
    constructor
    · intro h
      rcases pos_or_neg_mem hM A with h' | h'
      · exact absurd h' h
      · exact mem_of_deriv hM (SFormula.strong_pos _) (Deriv.posNegI (Deriv.ax h'))
    · intro h h'
      exact not_pos_and_neg_mem hM A h'
        (mem_of_deriv hM (SFormula.strong_neg _) (Deriv.posNegE (Deriv.ax h)))
  | and A B ihA ihB =>
    rw [eval_and, ihA, ihB]
    constructor
    · rintro ⟨hA, hB⟩
      exact mem_of_deriv hM (SFormula.strong_pos _) (Deriv.andI (Deriv.ax hA) (Deriv.ax hB))
    · intro h
      exact ⟨mem_of_deriv hM (SFormula.strong_pos _) (Deriv.andE1 (Deriv.ax h)),
        mem_of_deriv hM (SFormula.strong_pos _) (Deriv.andE2 (Deriv.ax h))⟩

end Maximal

/-! ### Classical valuations for consistent sets -/

/-- A strong consistent set is classically satisfiable: some valuation makes its asserted
sentences true and its strongly rejected sentences false (cf. Lemma 3.8.4). -/
theorem exists_valuation_of_strong {Δ : Set (SFormula α)} (hs : StrongSet Δ)
    (hc : Consistent Δ) :
    ∃ v : Valuation α, (∀ A, ⊹A ∈ Δ → A.eval v) ∧ (∀ A, ⊟A ∈ Δ → ¬ A.eval v) := by
  obtain ⟨M, hΔM, hM⟩ := exists_maximal_strongConsistent hs hc
  exact ⟨canonicalValuation M, fun A hA => (truth_lemma hM A).2 (hΔM hA),
    fun A hA h => not_pos_and_neg_mem hM A ((truth_lemma hM A).1 h) (hΔM hA)⟩

/-- The strong sentences of a set. -/
def strongPart (Γ : Set (SFormula α)) : Set (SFormula α) := {φ ∈ Γ | φ.Strong}

theorem strongPart_subset (Γ : Set (SFormula α)) : strongPart Γ ⊆ Γ := fun _ h => h.1

theorem strongSet_strongPart (Γ : Set (SFormula α)) : StrongSet (strongPart Γ) := fun _ h => h.2

/-- A consistent set has a valuation satisfying its strong part. -/
theorem exists_valuation {Γ : Set (SFormula α)} (hc : Consistent Γ) :
    ∃ v : Valuation α, (∀ A, ⊹A ∈ Γ → A.eval v) ∧ (∀ A, ⊟A ∈ Γ → ¬ A.eval v) := by
  obtain ⟨v, hp, hn⟩ := exists_valuation_of_strong (strongSet_strongPart Γ)
    (fun h => hc (h.weaken (strongPart_subset Γ)))
  exact ⟨v, fun A hA => hp A ⟨hA, SFormula.strong_pos A⟩,
    fun A hA => hn A ⟨hA, SFormula.strong_neg A⟩⟩

/-- For each weakly rejected member `⊖B` of a consistent set, some valuation satisfies the
strong part of the set and makes `B` false (cf. Lemma 3.8.5). -/
theorem exists_valuation_refuting {Γ : Set (SFormula α)} (hc : Consistent Γ) {B : Formula α}
    (hB : ⊖B ∈ Γ) :
    ∃ v : Valuation α,
      (∀ A, ⊹A ∈ Γ → A.eval v) ∧ (∀ A, ⊟A ∈ Γ → ¬ A.eval v) ∧ ¬ B.eval v := by
  have hcons : Consistent (insert (⊟B) (strongPart Γ)) := fun hbot =>
    hc (Deriv.weakRej (Deriv.sr2s (strongPart_subset Γ) (strongSet_strongPart Γ) hbot)
      (Deriv.ax hB))
  obtain ⟨v, hp, hn⟩ := exists_valuation_of_strong
    ((strongSet_strongPart Γ).insert (SFormula.strong_neg B)) hcons
  exact ⟨v, fun A hA => hp A (Or.inr ⟨hA, SFormula.strong_pos A⟩),
    fun A hA => hn A (Or.inr ⟨hA, SFormula.strong_neg A⟩), hn B (Or.inl rfl)⟩

/-! ### Model existence and completeness -/

/-- **Model existence**: over a countable language, every consistent set of signed
sentences has an ω-pointed model.

The point with index `f B` witnesses the weak rejection `⊖B`, for a fixed injection `f` of
sentences into `ω`; all other points satisfy just the strong part. Countability is the
book's standing assumption (p. 66). Its proof enumerates the weakly rejected members of
the set along `ω`, which additionally presupposes that there is at least one. -/
theorem model_existence [Countable α] {Γ : Set (SFormula α)} (hc : Consistent Γ) :
    ∃ V : PointedModel α, V.Models Γ := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat (Formula α)
  obtain ⟨v₀, hv₀p, hv₀n⟩ := exists_valuation hc
  have key : ∀ B, ⊖B ∈ Γ → ∃ v : Valuation α,
      (∀ A, ⊹A ∈ Γ → A.eval v) ∧ (∀ A, ⊟A ∈ Γ → ¬ A.eval v) ∧ ¬ B.eval v :=
    fun B hB => exists_valuation_refuting hc hB
  choose! w hw using key
  let V : PointedModel α := fun n => if h : ∃ B, ⊖B ∈ Γ ∧ f B = n then w h.choose else v₀
  have hV : ∀ n, (∀ A, ⊹A ∈ Γ → A.eval (V n)) ∧ (∀ A, ⊟A ∈ Γ → ¬ A.eval (V n)) := by
    intro n
    by_cases h : ∃ B, ⊖B ∈ Γ ∧ f B = n
    · simp only [V, h, ↓reduceDIte]
      exact ⟨(hw _ h.choose_spec.1).1, (hw _ h.choose_spec.1).2.1⟩
    · simp only [V, h, ↓reduceDIte]
      exact ⟨hv₀p, hv₀n⟩
  refine ⟨V, ?_⟩
  rintro ⟨s, A⟩ hψ
  cases s with
  | pos => exact fun x => (hV x).1 A hψ
  | neg => exact fun x => (hV x).2 A hψ
  | wrej =>
    have h : ∃ B, ⊖B ∈ Γ ∧ f B = f A := ⟨A, hψ, rfl⟩
    have hA : h.choose = A := hf h.choose_spec.2
    refine ⟨f A, ?_⟩
    simp only [V, h, ↓reduceDIte, hA]
    exact (hw A hψ).2.2

/-- **Completeness** (Theorem 3.8.3): over a countable language, what holds in every
ω-pointed model of the premisses is derivable from them. -/
theorem completeness [Countable α] {Γ : Set (SFormula α)} {c : Concl α} (h : Γ ⊨ᵇ c) :
    Γ ⊢ᵇ c := by
  by_contra hnd
  cases c with
  | bot =>
    obtain ⟨V, hV⟩ := model_existence hnd
    exact h V hV
  | sf φ =>
    obtain ⟨s, A⟩ := φ
    cases s with
    | pos =>
      have hc : Consistent (insert (⊖A) Γ) := fun hb => hnd (Deriv.sr2 hb)
      obtain ⟨V, hV⟩ := model_existence hc
      obtain ⟨x, hx⟩ := hV _ (Set.mem_insert _ _)
      exact hx (h V (hV.mono (Set.subset_insert _ _)) x)
    | neg =>
      have hc : Consistent (insert (⊖∼A) Γ) := fun hb => hnd (Deriv.posNegE (Deriv.sr2 hb))
      obtain ⟨V, hV⟩ := model_existence hc
      obtain ⟨x, hx⟩ := hV _ (Set.mem_insert _ _)
      exact hx (h V (hV.mono (Set.subset_insert _ _)) x)
    | wrej =>
      have hc : Consistent (insert (⊹A) Γ) := fun hb => hnd (Deriv.sr1 hb)
      obtain ⟨V, hV⟩ := model_existence hc
      obtain ⟨x, hx⟩ := h V (hV.mono (Set.subset_insert _ _))
      exact hx (hV _ (Set.mem_insert _ _) x)

/-- Soundness and completeness of BML with respect to ω-pointed models. -/
theorem deriv_iff_entails [Countable α] {Γ : Set (SFormula α)} {c : Concl α} :
    Γ ⊢ᵇ c ↔ Γ ⊨ᵇ c :=
  ⟨soundness, completeness⟩

end Multilateral.BML
