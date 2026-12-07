/-
Epistemic Multilateral Logic (EML): completeness with respect to S5.

Source: *Reasoning with Attitude*, Theorems 4.9.5 and 4.9.6 (pp. 138–139) and
Theorem 4.6.1 (p. 121).

The construction follows the book's in outline: the worlds are maximal sets that are
consistent for the evidence-preserving fragment. It differs in two ways. First, the given
set is extended to a maximal consistent set before the worlds are built, so that every
`◇A` is settled one way or the other; the resulting model is then universal, and there is
no accessibility relation to prove an equivalence. Second, nothing is assumed about EML
containing S5: Theorem 4.6.1, which the book's proof relies on, is derived here from
completeness instead.
-/
import Multilateral.EML.Consequences

namespace Multilateral.EML

universe u

variable {α : Type u}

open Formula

/-! ### Lindenbaum lemmas -/

/-- Consistency for derivations without `◇`-eliminations. The book calls a set
*S-consistent* if it is consistent in this sense (p. 138). -/
def FreeConsistent (Δ : Set (SFormula α)) : Prop := ¬ Δ ⊢° .bot

/-- The strong sets that are consistent without `◇`-eliminations. These are the candidate
worlds. -/
def StrongFree (w : Set (SFormula α)) : Prop := StrongSet w ∧ FreeConsistent w

private theorem not_deriv_sUnion {m : Mode} {c : Set (Set (SFormula α))}
    (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (hc : ∀ M ∈ c, ¬ Deriv m M .bot) :
    ¬ Deriv m (⋃₀ c) .bot := by
  intro hbot
  obtain ⟨Δ₀, hΔ₀, hfin, d⟩ := hbot.finite_support
  obtain ⟨M, hM, hsub⟩ :=
    DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hne hchain.directedOn hfin hΔ₀
  exact hc M hM (d.weaken hsub)

/-- Every consistent set extends to a maximal consistent set. -/
theorem exists_maximal_consistent {Γ : Set (SFormula α)} (hc : Consistent Γ) :
    ∃ M, Γ ⊆ M ∧ Maximal Consistent M := by
  refine zorn_subset_nonempty {M | Consistent M} ?_ Γ hc
  intro c hcS hchain hne
  exact ⟨⋃₀ c, not_deriv_sUnion hchain hne fun M hM => hcS hM,
    fun s hs => Set.subset_sUnion_of_mem hs⟩

/-- Every strong set that is consistent without `◇`-eliminations extends to a maximal
such set. -/
theorem exists_maximal_strongFree {Δ : Set (SFormula α)} (h : StrongFree Δ) :
    ∃ w, Δ ⊆ w ∧ Maximal StrongFree w := by
  refine zorn_subset_nonempty {w | StrongFree w} ?_ Δ h
  intro c hcS hchain hne
  refine ⟨⋃₀ c, ⟨?_, not_deriv_sUnion hchain hne fun M hM => (hcS hM).2⟩,
    fun s hs => Set.subset_sUnion_of_mem hs⟩
  rintro φ ⟨M, hM, hφ⟩
  exact (hcS hM).1 φ hφ

/-! ### Maximal consistent sets -/

section MaximalConsistent

variable {M : Set (SFormula α)}

/-- A maximal consistent set contains what it derives. -/
theorem mem_of_deriv (hM : Maximal Consistent M) {φ : SFormula α} (h : M ⊢ᵉ φ) : φ ∈ M :=
  hM.2 (y := insert φ M) (fun hbot => hM.1 (Deriv.cut_bot h hbot))
    (Set.subset_insert φ M) (Set.mem_insert φ M)

/-- A maximal consistent set settles every `◇A`: it asserts it or strongly rejects it. -/
theorem posDia_or_negDia_mem (hM : Maximal Consistent M) (A : Formula α) :
    ⊹◇A ∈ M ∨ ⊟◇A ∈ M := by
  by_cases h : ⊹◇A ∈ M
  · exact Or.inl h
  · right
    have hinc : insert (⊹◇A) M ⊢ᵉ .bot := by
      by_contra hcons
      exact h (hM.2 (y := insert (⊹◇A) M) hcons (Set.subset_insert _ _) (Set.mem_insert _ _))
    have hw : M ⊢ᵉ ⊖◇A := Deriv.sr1 hinc
    refine mem_of_deriv hM (Deriv.sr3 ?_)
    exact Deriv.weakRej (Deriv.posDiaI (Deriv.wassDiaE (Deriv.hyp _ _))) (hw.weaken_insert _)

end MaximalConsistent

/-! ### Worlds -/

section World

variable {w : Set (SFormula α)}

/-- A world contains the strong sentences it derives without `◇`-eliminations. -/
theorem world_mem_of_deriv (hw : Maximal StrongFree w) {φ : SFormula α} (hφ : φ.Strong)
    (h : w ⊢° φ) : φ ∈ w :=
  hw.2 (y := insert φ w) ⟨hw.1.1.insert hφ, fun hbot => hw.1.2 (Deriv.cut_bot h hbot)⟩
    (Set.subset_insert φ w) (Set.mem_insert φ w)

/-- A world decides every sentence. -/
theorem world_pos_or_neg (hw : Maximal StrongFree w) (A : Formula α) :
    ⊹A ∈ w ∨ ⊟A ∈ w := by
  by_cases h : ⊹A ∈ w
  · exact Or.inl h
  · refine Or.inr (world_mem_of_deriv hw (SFormula.strong_neg A)
      (Deriv.sr1s subset_rfl hw.1.1 ?_))
    by_contra hcons
    exact h (hw.2 (y := insert (⊹A) w) ⟨hw.1.1.insert (SFormula.strong_pos A), hcons⟩
      (Set.subset_insert _ _) (Set.mem_insert _ _))

theorem world_not_pos_and_neg (hw : Maximal StrongFree w) (A : Formula α) (h₁ : ⊹A ∈ w)
    (h₂ : ⊟A ∈ w) : False :=
  hw.1.2 (Deriv.strongRej (Deriv.ax h₁) (Deriv.ax h₂))

end World

/-! ### The canonical model -/

/-- The strong sentences of a set. -/
def strongPart (M : Set (SFormula α)) : Set (SFormula α) := {φ ∈ M | φ.Strong}

theorem strongPart_subset (M : Set (SFormula α)) : strongPart M ⊆ M := fun _ h => h.1

theorem strongSet_strongPart (M : Set (SFormula α)) : StrongSet (strongPart M) :=
  fun _ h => h.2

/-- The worlds of the canonical model for `M`: the maximal strong sets, consistent without
`◇`-eliminations, that contain the strong part of `M`. -/
def CanonWorld (M : Set (SFormula α)) : Type u :=
  {w : Set (SFormula α) // strongPart M ⊆ w ∧ Maximal StrongFree w}

/-- The canonical valuation: an atom is true at a world if the world asserts it. -/
def canonVal (M : Set (SFormula α)) : CanonWorld M → Valuation α :=
  fun w p => ⊹(atom p) ∈ w.1

section Canonical

variable {M : Set (SFormula α)}

/-- If a consistent set weakly asserts `A`, some world asserts `A`. This is where Smileian
reductio* is used: were `+A` inconsistent with the strong part of `M` without
`◇`-eliminations, (SR₁*) would give `−A`. -/
theorem exists_world_pos (hc : Consistent M) {A : Formula α} (hA : M ⊢ᵉ ⊕A) :
    ∃ w : CanonWorld M, ⊹A ∈ w.1 := by
  have hsf : StrongFree (insert (⊹A) (strongPart M)) :=
    ⟨(strongSet_strongPart M).insert (SFormula.strong_pos A), fun hbot =>
      hc (Deriv.weakAss hA (Deriv.sr1s (strongPart_subset M) (strongSet_strongPart M) hbot))⟩
  obtain ⟨w, hsub, hw⟩ := exists_maximal_strongFree hsf
  exact ⟨⟨w, (Set.subset_insert _ _).trans hsub, hw⟩, hsub (Set.mem_insert _ _)⟩

/-- If a consistent set weakly rejects `A`, some world strongly rejects `A`. -/
theorem exists_world_neg (hc : Consistent M) {A : Formula α} (hA : M ⊢ᵉ ⊖A) :
    ∃ w : CanonWorld M, ⊟A ∈ w.1 := by
  have hsf : StrongFree (insert (⊟A) (strongPart M)) :=
    ⟨(strongSet_strongPart M).insert (SFormula.strong_neg A), fun hbot =>
      hc (Deriv.weakRej (Deriv.sr2s (strongPart_subset M) (strongSet_strongPart M) hbot) hA)⟩
  obtain ⟨w, hsub, hw⟩ := exists_maximal_strongFree hsf
  exact ⟨⟨w, (Set.subset_insert _ _).trans hsub, hw⟩, hsub (Set.mem_insert _ _)⟩

/-- The canonical model of a consistent set has a world. -/
theorem nonempty_canonWorld (hc : Consistent M) : Nonempty (CanonWorld M) := by
  have hsf : StrongFree (strongPart M) :=
    ⟨strongSet_strongPart M, fun hbot => hc (hbot.ofFree.weaken (strongPart_subset M))⟩
  obtain ⟨w, hsub, hw⟩ := exists_maximal_strongFree hsf
  exact ⟨⟨w, hsub, hw⟩⟩

/-- Truth lemma: at a world of the canonical model of a maximal consistent set, exactly
the asserted sentences are true. -/
theorem truth_lemma (hM : Maximal Consistent M) (A : Formula α) (w : CanonWorld M) :
    A.uEval (canonVal M) w ↔ ⊹A ∈ w.1 := by
  induction A generalizing w with
  | atom p => exact Iff.rfl
  | neg A ih =>
    show ¬ A.uEval (canonVal M) w ↔ _
    rw [ih w]
    constructor
    · intro h
      rcases world_pos_or_neg w.2.2 A with h' | h'
      · exact absurd h' h
      · exact world_mem_of_deriv w.2.2 (SFormula.strong_pos _) (Deriv.posNegI (Deriv.ax h'))
    · intro h h'
      exact world_not_pos_and_neg w.2.2 A h'
        (world_mem_of_deriv w.2.2 (SFormula.strong_neg _) (Deriv.posNegE (Deriv.ax h)))
  | and A B ihA ihB =>
    show A.uEval (canonVal M) w ∧ B.uEval (canonVal M) w ↔ _
    rw [ihA w, ihB w]
    constructor
    · rintro ⟨hA, hB⟩
      exact world_mem_of_deriv w.2.2 (SFormula.strong_pos _)
        (Deriv.andI (Deriv.ax hA) (Deriv.ax hB))
    · intro h
      exact ⟨world_mem_of_deriv w.2.2 (SFormula.strong_pos _) (Deriv.andE1 (Deriv.ax h)),
        world_mem_of_deriv w.2.2 (SFormula.strong_pos _) (Deriv.andE2 (Deriv.ax h))⟩
  | dia A ih =>
    show (∃ v, A.uEval (canonVal M) v) ↔ _
    constructor
    · -- `A` is true at some world `v`; then `M` cannot strongly reject `◇A`.
      rintro ⟨v, hv⟩
      have hvA : ⊹A ∈ v.1 := (ih v).1 hv
      rcases posDia_or_negDia_mem hM A with h | h
      · exact w.2.1 ⟨h, SFormula.strong_pos _⟩
      · have hv' : ⊟◇A ∈ v.1 := v.2.1 ⟨h, SFormula.strong_neg _⟩
        exact absurd (Deriv.strongRej
          (Deriv.posDiaI (Deriv.wass_of_pos (Deriv.ax hvA))) (Deriv.ax hv')) v.2.2.1.2
    · -- `w` asserts `◇A`; then so does `M`, which therefore weakly asserts `A`.
      intro h
      have hA : M ⊢ᵉ ⊕A := by
        rcases posDia_or_negDia_mem hM A with h' | h'
        · exact Deriv.posDiaE (Deriv.ax h')
        · exact absurd (Deriv.strongRej (Deriv.ax h)
            (Deriv.ax (w.2.1 ⟨h', SFormula.strong_neg _⟩))) w.2.2.1.2
      obtain ⟨v, hv⟩ := exists_world_pos hM.1 hA
      exact ⟨v, (ih v).2 hv⟩

/-- The canonical model of a maximal consistent set satisfies it. -/
theorem usat_canon (hM : Maximal Consistent M) : ∀ ψ ∈ M, USat (canonVal M) ψ := by
  rintro ⟨s, A⟩ hψ
  cases s with
  | pos => exact fun w => (truth_lemma hM A w).2 (w.2.1 ⟨hψ, SFormula.strong_pos A⟩)
  | neg =>
    exact fun w hA => world_not_pos_and_neg w.2.2 A ((truth_lemma hM A w).1 hA)
      (w.2.1 ⟨hψ, SFormula.strong_neg A⟩)
  | wrej =>
    obtain ⟨w, hw⟩ := exists_world_neg hM.1 (Deriv.ax hψ)
    exact ⟨w, fun hA => world_not_pos_and_neg w.2.2 A ((truth_lemma hM A w).1 hA) hw⟩
  | wass =>
    obtain ⟨w, hw⟩ := exists_world_pos hM.1 (Deriv.ax hψ)
    exact ⟨w, (truth_lemma hM A w).2 hw⟩

end Canonical

/-! ### Model existence -/

/-- Every consistent set of signed sentences has a universal model. -/
theorem model_existence_universal {Γ : Set (SFormula α)} (hc : Consistent Γ) :
    ∃ (ι : Type u) (_ : Nonempty ι) (V : ι → Valuation α), ∀ ψ ∈ Γ, USat V ψ := by
  obtain ⟨M, hΓM, hM⟩ := exists_maximal_consistent hc
  exact ⟨CanonWorld M, nonempty_canonWorld hM.1, canonVal M,
    fun ψ hψ => usat_canon hM ψ (hΓM hψ)⟩

/-- A universal model as a Kripke model in which every world sees every world. -/
def S5Model.ofUniversal {ι : Type u} (V : ι → Valuation α) : S5Model α where
  World := ι
  rel := fun _ _ => True
  equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  val := V

theorem sat_ofUniversal {ι : Type u} (V : ι → Valuation α) (A : Formula α) (x : ι) :
    (S5Model.ofUniversal V).Sat A x ↔ A.uEval V x := by
  induction A generalizing x with
  | atom p => exact Iff.rfl
  | neg A ih => exact not_congr (ih x)
  | and A B ihA ihB => exact and_congr (ihA x) (ihB x)
  | dia A ih =>
    exact ⟨fun ⟨y, _, hy⟩ => ⟨y, (ih y).1 hy⟩, fun ⟨y, hy⟩ => ⟨y, trivial, (ih y).2 hy⟩⟩

theorem sat_tr_ofUniversal {ι : Type u} (V : ι → Valuation α) (φ : SFormula α) (x : ι) :
    (S5Model.ofUniversal V).Sat (tr φ) x ↔ USat V φ := by
  have key : ∀ (B : Formula α), (S5Model.ofUniversal V).Sat (□B) x ↔ ∀ y, B.uEval V y :=
    fun B => ((S5Model.ofUniversal V).sat_box B x).trans
      ⟨fun h y => (sat_ofUniversal V B y).1 (h y trivial),
        fun h y _ => (sat_ofUniversal V B y).2 (h y)⟩
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact key A
  | neg => exact key (∼A)
  | wrej =>
    show ¬ (S5Model.ofUniversal V).Sat (□A) x ↔ ∃ y, ¬ A.uEval V y
    rw [key A]
    exact not_forall
  | wass =>
    show ¬ (S5Model.ofUniversal V).Sat (□∼A) x ↔ ∃ y, A.uEval V y
    rw [key (∼A)]
    exact not_forall.trans (exists_congr fun y => not_not)

/-- **Model existence** (Theorem 4.9.6): if `Γ` is consistent, some S5 model satisfies
`τ[Γ]`. -/
theorem model_existence {Γ : Set (SFormula α)} (hc : Consistent Γ) :
    ∃ (M : S5Model α) (x : M.World), ∀ ψ ∈ Γ, M.Sat (tr ψ) x := by
  obtain ⟨ι, ⟨x⟩, V, hV⟩ := model_existence_universal hc
  exact ⟨S5Model.ofUniversal V, x, fun ψ hψ => (sat_tr_ofUniversal V ψ x).2 (hV ψ hψ)⟩

/-! ### Completeness -/

/-- Completeness for absurdity: if `τ[Γ]` is not S5-satisfiable then `Γ ⊢EML ⊥`. -/
theorem completeness_bot {Γ : Set (SFormula α)}
    (h : ∀ (M : S5Model α) (x : M.World), ¬ ∀ ψ ∈ Γ, M.Sat (tr ψ) x) : Γ ⊢ᵉ .bot := by
  by_contra hc
  obtain ⟨M, x, hM⟩ := model_existence hc
  exact h M x hM

/-- **Completeness** (Theorem 4.9.5): if `τ[Γ] ⊨S5 τ(φ)` then `Γ ⊢EML φ`. -/
theorem completeness {Γ : Set (SFormula α)} {φ : SFormula α} (h : tr '' Γ ⊨ˢ tr φ) :
    Γ ⊢ᵉ φ := by
  by_contra hnd
  -- A model of `Γ` together with the contradictory of `φ` refutes the entailment.
  have refute : ∀ {χ : SFormula α}, Consistent (insert χ Γ) →
      ∃ (M : S5Model α) (x : M.World), M.Sat (tr χ) x ∧ M.Sat (tr φ) x := by
    intro χ hc
    obtain ⟨M, x, hM⟩ := model_existence hc
    refine ⟨M, x, hM χ (Or.inl rfl), h M x ?_⟩
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hM ψ (Or.inr hψ)
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos =>
    obtain ⟨M, x, h₁, h₂⟩ := refute (χ := ⊖A) fun hb => hnd (Deriv.sr2 hb)
    exact h₁ h₂
  | neg =>
    obtain ⟨M, x, h₁, h₂⟩ := refute (χ := ⊕A) fun hb => hnd (Deriv.sr3 hb)
    exact h₁ h₂
  | wrej =>
    obtain ⟨M, x, h₁, h₂⟩ := refute (χ := ⊹A) fun hb => hnd (Deriv.sr1 hb)
    exact h₂ h₁
  | wass =>
    obtain ⟨M, x, h₁, h₂⟩ := refute (χ := ⊟A) fun hb => hnd (Deriv.sr4 hb)
    exact h₂ h₁

/-- EML is sound and complete with respect to S5 under the translation `τ`. -/
theorem deriv_iff_s5Entails {Γ : Set (SFormula α)} {φ : SFormula α} :
    Γ ⊢ᵉ φ ↔ tr '' Γ ⊨ˢ tr φ :=
  ⟨soundness, completeness⟩

/-! ### EML extends S5 -/

namespace Formula

/-- Uniform substitution of sentences for atoms. -/
def subst (σ : α → Formula α) : Formula α → Formula α
  | atom p => σ p
  | neg A => neg (subst σ A)
  | and A B => and (subst σ A) (subst σ B)
  | dia A => dia (subst σ A)

end Formula

/-- The model in which an atom `p` is true where `σ p` is true in `M`. -/
def S5Model.substModel (M : S5Model α) (σ : α → Formula α) : S5Model α where
  World := M.World
  rel := M.rel
  equiv := M.equiv
  val := fun x p => M.Sat (σ p) x

theorem sat_subst (M : S5Model α) (σ : α → Formula α) (A : Formula α) (x : M.World) :
    M.Sat (A.subst σ) x ↔ (M.substModel σ).Sat A x := by
  induction A generalizing x with
  | atom p => exact Iff.rfl
  | neg A ih => exact not_congr (ih x)
  | and A B ihA ihB => exact and_congr (ihA x) (ihB x)
  | dia A ih => exact exists_congr fun y => and_congr Iff.rfl (ih y)

/-- **Theorem 4.6.1**: EML extends S5. If `Γ ⊨S5 A`, then for every substitution `σ`,
`{+σ[B] ∣ B ∈ Γ} ⊢EML +σ[A]`. -/
theorem s5_embedding (σ : α → Formula α) {Γ : Set (Formula α)} {A : Formula α}
    (h : Γ ⊨ˢ A) : (fun B => ⊹(B.subst σ)) '' Γ ⊢ᵉ ⊹(A.subst σ) := by
  refine completeness ?_
  intro M x hΓ
  show M.Sat (□(A.subst σ)) x
  rw [M.sat_box]
  intro y hy
  rw [sat_subst]
  refine h (M.substModel σ) y fun B hB => ?_
  rw [← sat_subst]
  have hB' : M.Sat (□(B.subst σ)) x := hΓ _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
  exact (M.sat_box _ x).1 hB' y hy

end Multilateral.EML
