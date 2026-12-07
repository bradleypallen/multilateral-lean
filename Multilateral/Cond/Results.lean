/-
Multilateral logic with conditionals: results.

Source: *Reasoning with Attitude*, Chapter 8.

The main result is negative. With the rules for conditional strong rejection, (⇒₋CP) and
(−→I.), the calculus derives absurdity from no premisses: `(p ∧ ¬p) → p` is both strongly
asserted and strongly rejected. No side premisses are involved, so the side conditions on
conditional proof play no part, and the result holds on both options of §8.7.
-/
import Multilateral.Cond.Calculus

namespace Multilateral.Cond

universe u

variable {α : Type u}

open Formula Deriv

/-- No side premisses of a given kind. -/
local macro "none" : term => `(fun x hx => absurd hx (Set.notMem_empty x))

section

variable {S : System} {st : Bool} {Γ : Set (Item α)} {m : Mood} {A B C : Formula α}

/-! ### The calculus is inconsistent -/

/-- **The conditional calculus of Chapter 8 is inconsistent.** Whenever the rules for
conditional strong rejection are present, absurdity is derivable from no premisses. From
the assumption `+(p ∧ ¬p)` one derives `+p` and also `−p`; (⇒₊CP) and (⇒₋CP) discharge it;
(+→I.) and (−→I.) give `+((p ∧ ¬p) → p)` and `−((p ∧ ¬p) → p)`; Strong Rejection gives
absurdity. -/
theorem inconsistent (S : System) (hS : S.allSigns = true) (m : Mood) (p : Formula α) :
    (∅ : Set (Item α)) ⊢[S] .bot := by
  have hpos : (∅ : Set (Item α)) ⊢[S] ⊹(cond m (p ⋏ ∼p) p) :=
    condI (Or.inl hS) (cp (Or.inl hS) ∅ ∅ none none none (andE1 (hyp _ _)))
  have hneg : (∅ : Set (Item α)) ⊢[S] ⊟(cond m (p ⋏ ∼p) p) :=
    condI (Or.inl hS) (cp (Or.inl hS) ∅ ∅ none none none (posNegE (andE2 (hyp _ _))))
  exact strongRej hpos hneg

/-- Content conditionals (§8.7, first option) are inconsistent. -/
theorem content_inconsistent (m : Mood) (p : Formula α) :
    (∅ : Set (Item α)) ⊢[content] .bot :=
  inconsistent content rfl m p

/-- Inferential conditionals (§8.7, second option) are inconsistent. -/
theorem inferential_inconsistent (m : Mood) (p : Formula α) :
    (∅ : Set (Item α)) ⊢[inferential] .bot :=
  inconsistent inferential rfl m p

/-! ### Derivations displayed in the book -/

/-- The modus tollens-esque rule of p. 231: from `+¬B` and `⇒₊(A, B)` infer `+¬A`. It
applies (⇒₊MP) inside Smileian reductio*. -/
theorem modusTollens (hmp : S.mpStar = true) :
    ({⊹∼B, Item.ca m .pos A B} : Set (Item α)) ⊢[S] ⊹∼A :=
  posNegI (sr1s (Δ := {⊹∼B, Item.ca m .pos A B}) subset_rfl
    (by rintro φ (rfl | rfl) <;> trivial)
    (strongRej (mp (Or.inr rfl) (Or.inr hmp) (hyp _ _) (ax (Or.inr (Or.inr rfl))))
      (posNegE (ax (Or.inr (Or.inl rfl))))))

private theorem flag (hc : S.cpStar = false ∨ S.mpStar = true) :
    (false || S.cpStar) = false ∨ S.mpStar = true := by
  rcases hc with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr h

/-- First derivation of p. 239: from `+¬(A → B)` infer `+(A → ¬B)`. -/
theorem cond_neg_of_neg_cond (hS : S.allSigns = true)
    (hc : S.cpStar = false ∨ S.mpStar = true) :
    ({⊹∼(cond m A B)} : Set (Item α)) ⊢[S] ⊹(cond m A ∼B) := by
  have hθ : ({⊹∼(cond m A B)} : Set (Item α)) ⊢[S] Item.ca m .neg A B :=
    condE (Or.inl hS) (posNegE (ax rfl))
  refine condI (Or.inr rfl) (cp (Or.inr rfl) ∅ {Item.ca m .neg A B} none
    (by rintro θ rfl; trivial) (by rintro θ rfl; exact hθ) ?_)
  exact posNegI (mp (Or.inl hS) (flag hc) (hyp _ _) (ax (Or.inr (Or.inr rfl))))

/-- Second derivation of p. 239: from `+(A → ¬B)` infer `+¬(A → B)`. -/
theorem neg_cond_of_cond_neg (hS : S.allSigns = true)
    (hc : S.cpStar = false ∨ S.mpStar = true) :
    ({⊹(cond m A ∼B)} : Set (Item α)) ⊢[S] ⊹∼(cond m A B) := by
  have hθ : ({⊹(cond m A ∼B)} : Set (Item α)) ⊢[S] Item.ca m .pos A ∼B :=
    condE (Or.inr rfl) (ax rfl)
  refine posNegI (condI (Or.inl hS) (cp (Or.inl hS) ∅ {Item.ca m .pos A ∼B} none
    (by rintro θ rfl; trivial) (by rintro θ rfl; exact hθ) ?_))
  exact posNegE (mp (Or.inr rfl) (flag hc) (hyp _ _) (ax (Or.inr (Or.inr rfl))))

/-- Identity (p. 249): `A → A` is a theorem. -/
theorem identity : (∅ : Set (Item α)) ⊢[S] ⊹(cond m A A) :=
  condI (Or.inr rfl) (cp (Or.inr rfl) ∅ ∅ none none none (hyp _ _))

/-- Modus Ponens (p. 249): `A → B` and `A` jointly entail `B`. -/
theorem modusPonens : ({⊹(cond m A B), ⊹A} : Set (Item α)) ⊢[S] ⊹B :=
  mp (Or.inr rfl) (Or.inl rfl) (ax (Or.inr rfl)) (condE (Or.inr rfl) (ax (Or.inl rfl)))

/-- Conjunctive Consequents (p. 249): `A → (B ∧ C)` entails `A → B`. -/
theorem conjunctiveConsequents (hc : S.cpStar = false ∨ S.mpStar = true) :
    ({⊹(cond m A (B ⋏ C))} : Set (Item α)) ⊢[S] ⊹(cond m A B) := by
  have hθ : ({⊹(cond m A (B ⋏ C))} : Set (Item α)) ⊢[S] Item.ca m .pos A (B ⋏ C) :=
    condE (Or.inr rfl) (ax rfl)
  refine condI (Or.inr rfl) (cp (Or.inr rfl) ∅ {Item.ca m .pos A (B ⋏ C)} none
    (by rintro θ rfl; trivial) (by rintro θ rfl; exact hθ) ?_)
  exact andE1 (mp (Or.inr rfl) (flag hc) (hyp _ _) (ax (Or.inr (Or.inr rfl))))

/-- (Suppositional CP), p. 246, follows from (⇒₊CP). -/
theorem suppositionalCP (h : Deriv S st (insert (Item.sup m A) Γ) (Item.sup m B)) :
    Deriv S st Γ (Item.ca m .pos A B) :=
  cp (Or.inr rfl) {B} ∅ (by rintro C rfl; exact h) none none
    (ax (Or.inr (Or.inl ⟨B, rfl, rfl⟩)))

/-- Conversely, a conditional assertion licenses the inference between suppositions. -/
theorem sup_of_ca (h : Deriv S st Γ (Item.ca m .pos A B)) :
    Deriv S st (insert (Item.sup m A) Γ) (Item.sup m B) :=
  supCa (hyp _ _) (h.weaken_insert _)

/-- Import-Export, right to left (pp. 251–253): `(A ∧ B) → C` entails `A → (B → C)`,
given the book's condition (i), that supposing `B` commits one to supposing `A`. On the
reading formalized here its conditions (ii) and (iii) are not needed, because the premiss
is turned into a conditional assertion outside the subderivations. -/
theorem importExport (hc : S.cpStar = false ∨ S.mpStar = true)
    (hi : Deriv S (false || S.cpStar)
      (insert (Item.sup m B)
        (insert (⊹A) ((fun X => ⊹X) '' ∅ ∪ {Item.ca m .pos (A ⋏ B) C})))
      (Item.sup m A)) :
    ({⊹(cond m (A ⋏ B) C)} : Set (Item α)) ⊢[S] ⊹(cond m A (cond m B C)) := by
  have hθ : ({⊹(cond m (A ⋏ B) C)} : Set (Item α)) ⊢[S] Item.ca m .pos (A ⋏ B) C :=
    condE (Or.inr rfl) (ax rfl)
  refine condI (Or.inr rfl) (cp (Or.inr rfl) ∅ {Item.ca m .pos (A ⋏ B) C} none
    (by rintro θ rfl; trivial) (by rintro θ rfl; exact hθ) ?_)
  refine condI (Or.inr rfl) (cp (Or.inr rfl) {A} {Item.ca m .pos (A ⋏ B) C}
    (by rintro X rfl; exact hi) (by rintro θ rfl; trivial)
    (by rintro θ rfl; exact ax (Or.inr (Or.inr rfl))) ?_)
  have hst : ((false || S.cpStar) || S.cpStar) = false ∨ S.mpStar = true := by
    rcases hc with h | h
    · exact Or.inl (by simp [h])
    · exact Or.inr h
  exact mp (Or.inr rfl) hst (andI (ax (Or.inr (Or.inl ⟨A, rfl, rfl⟩))) (hyp _ _))
    (ax (Or.inr (Or.inr rfl)))

/-! ### Factual premisses and the collapse into the material conditional

The (𝕊ᴵ-Inference) rule lets every asserted factual sentence be used under any indicative
supposition (p. 245). So a factual sentence that contradicts the antecedent can be used
too, and the indicative conditional follows from the material one for factual sentences.
The book argues that this collapse is blocked (pp. 253–255), but considers only the
derivation that goes through Import-Export. These derivations use only the rules for
conditional strong assertion. -/

/-- For factual `A`, `+¬A` entails `+(A → B)` for every `B`. -/
theorem ind_of_neg (hA : A.Boolean) :
    ({⊹∼A} : Set (Item α)) ⊢[S] ⊹(cond .ind A B) := by
  refine condI (Or.inr rfl) (cp (Or.inr rfl) {∼A} ∅ ?_ none none ?_)
  · rintro X rfl
    exact supInf ∅ {∼A} none (by rintro X rfl; exact ax (Or.inr rfl))
      (by rintro X rfl; exact hA) (Or.inl rfl) (hyp _ _)
      (ax (Or.inr ⟨∼A, Or.inr rfl, rfl⟩))
  · exact exFalso_pos
      (strongRej (hyp _ _) (posNegE (ax (Or.inr (Or.inl ⟨∼A, rfl, rfl⟩))))) B

/-- For factual `A` and `B`, the material conditional entails the indicative one. -/
theorem ind_of_imp (hA : A.Boolean) (hB : B.Boolean) :
    ({⊹(A ⇒ B)} : Set (Item α)) ⊢[S] ⊹(cond .ind A B) := by
  refine condI (Or.inr rfl) (cp (Or.inr rfl) {A ⇒ B} ∅ ?_ none none ?_)
  · rintro X rfl
    exact supInf ∅ {A ⇒ B} none (by rintro X rfl; exact ax (Or.inr rfl))
      (by rintro X rfl; exact ⟨hA, hB⟩) (Or.inl rfl) (hyp _ _)
      (ax (Or.inr ⟨A ⇒ B, Or.inr rfl, rfl⟩))
  · have hs : StrongSet (insert (⊹A) ((fun X => ⊹X) '' {A ⇒ B} ∪ (∅ : Set (Item α)))) := by
      rintro φ (rfl | ⟨X, -, rfl⟩ | h)
      · trivial
      · trivial
      · exact absurd h (Set.notMem_empty φ)
    refine sr2s subset_rfl hs ?_
    have hI : Deriv S true
        (insert (⊟B) (insert (⊹A) ((fun X => ⊹X) '' {A ⇒ B} ∪ (∅ : Set (Item α)))))
        (⊹∼(A ⋏ ∼B)) :=
      ax (Or.inr (Or.inr (Or.inl ⟨A ⇒ B, rfl, rfl⟩)))
    exact strongRej (andI (ax (Or.inr (Or.inl rfl))) (posNegI (hyp _ _))) (posNegE hI)

end

/-! ### The trivialization of §8.7

With conditional proof unrestricted and modus ponens usable in Smileian reductio*, as the
rules are first stated, `◇¬A → ¬A` is a theorem and the epistemic modal collapses
(p. 264). Only the rules for conditional strong assertion are used. -/

/-- `If it might be that not A, then not A` is a theorem of the initial calculus. -/
theorem trivialization (A : Formula α) :
    (∅ : Set (Item α)) ⊢[initial.positive] ⊹(cond .ind (◇∼A) ∼A) := by
  have hθ : (∅ : Set (Item α)) ⊢[initial.positive] Item.ca .ind .pos A □A :=
    cp (Or.inr rfl) ∅ ∅ none none none (boxI (hyp _ _))
  refine condI (Or.inr rfl) (cp (Or.inr rfl) ∅ {Item.ca .ind .pos A □A} none
    (by rintro θ rfl; trivial) (by rintro θ rfl; exact hθ) ?_)
  have hs : StrongSet (insert (⊹◇∼A)
      ((fun X => ⊹X) '' (∅ : Set (Formula α)) ∪ {Item.ca .ind .pos A □A})) := by
    rintro φ (rfl | ⟨X, hX, -⟩ | rfl)
    · trivial
    · exact absurd hX (Set.notMem_empty X)
    · trivial
  refine posNegI (sr1s subset_rfl hs ?_)
  have hbox : Deriv initial.positive true
      (insert (⊹A) (insert (⊹◇∼A)
        ((fun X => ⊹X) '' (∅ : Set (Formula α)) ∪ {Item.ca .ind .pos A □A})))
      (⊹∼◇∼A) :=
    mp (Or.inr rfl) (Or.inr rfl) (hyp _ _) (ax (Or.inr (Or.inr (Or.inr rfl))))
  exact strongRej (ax (Or.inr (Or.inl rfl))) (posNegE hbox)

/-- The epistemic modal collapses in the initial calculus: `+◇¬A ⊢ +¬A`. -/
theorem modal_collapse (A : Formula α) :
    ({⊹◇∼A} : Set (Item α)) ⊢[initial.positive] ⊹∼A :=
  mp (Or.inr rfl) (Or.inl rfl) (ax rfl)
    (condE (Or.inr rfl) ((trivialization A).weaken (Set.empty_subset _)))

/-! ### Without the rules for conditional rejection the calculus is consistent

Reading every conditional as the material conditional, `◇A` as `A`, and every attitude
expression as plain truth or falsity makes all the remaining rules classically valid. -/

/-- A force marker applied to a truth value. -/
def sgn : Sign → Prop → Prop
  | .pos, P => P
  | .wass, P => P
  | .neg, P => ¬ P
  | .wrej, P => ¬ P

namespace Formula

/-- The classical reading of a sentence. -/
def cl (v : α → Prop) : Formula α → Prop
  | atom p => v p
  | neg A => ¬ cl v A
  | and A B => cl v A ∧ cl v B
  | dia A => cl v A
  | cond _ A B => cl v A → cl v B

end Formula

/-- The classical reading of an attitude expression. -/
def Item.cl (v : α → Prop) : Item α → Prop
  | .sf s A => sgn s (A.cl v)
  | .sup _ A => A.cl v
  | .ca _ s A B => A.cl v → sgn s (B.cl v)

/-- The classical reading of a conclusion. -/
def Concl.cl (v : α → Prop) : Concl α → Prop
  | .bot => False
  | .it i => i.cl v

private theorem cl_insert {v : α → Prop} {Γ : Set (Item α)} {φ : Item α}
    (hΓ : ∀ i ∈ Γ, i.cl v) (hφ : φ.cl v) : ∀ i ∈ insert φ Γ, i.cl v := by
  rintro i (rfl | hi)
  · exact hφ
  · exact hΓ i hi

/-- With only the rules for conditional strong assertion, every derivation is classically
valid under the classical reading. -/
theorem sound_classical {S : System} {st : Bool} {Γ : Set (Item α)} {c : Concl α}
    (h : Deriv S st Γ c) (hS : S.allSigns = false) (v : α → Prop) :
    (∀ i ∈ Γ, i.cl v) → c.cl v := by
  have pos_of : ∀ {s : Sign}, S.allSigns = true ∨ s = .pos → s = .pos := by
    rintro s (h | h)
    · rw [hS] at h; cases h
    · exact h
  induction h with
  | ax hφ => exact fun hΓ => hΓ _ hφ
  | strongRej _ _ ih₁ ih₂ => exact fun hΓ => ih₂ hΓ (ih₁ hΓ)
  | sr1s hΔ _ _ ih => exact fun hΓ hA => ih (cl_insert (fun i hi => hΓ i (hΔ hi)) hA)
  | sr2s hΔ _ _ ih =>
    intro hΓ
    by_contra hA
    exact ih (cl_insert (fun i hi => hΓ i (hΔ hi)) hA)
  | weakRej _ _ ih₁ ih₂ => exact fun hΓ => ih₂ hΓ (ih₁ hΓ)
  | sr1 _ ih => exact fun hΓ hA => ih (cl_insert hΓ hA)
  | sr2 _ ih =>
    intro hΓ
    by_contra hA
    exact ih (cl_insert hΓ hA)
  | weakAss _ _ ih₁ ih₂ => exact fun hΓ => ih₂ hΓ (ih₁ hΓ)
  | sr3 _ ih => exact fun hΓ hA => ih (cl_insert hΓ hA)
  | sr4 _ ih =>
    intro hΓ
    by_contra hA
    exact ih (cl_insert hΓ hA)
  | negNegI _ ih => exact fun hΓ h => h (ih hΓ)
  | negNegE _ ih =>
    intro hΓ
    by_contra hA
    exact ih hΓ hA
  | posNegI _ ih => exact fun hΓ => ih hΓ
  | posNegE _ ih => exact fun hΓ => ih hΓ
  | andI _ _ ih₁ ih₂ => exact fun hΓ => ⟨ih₁ hΓ, ih₂ hΓ⟩
  | andE1 _ ih => exact fun hΓ => (ih hΓ).1
  | andE2 _ ih => exact fun hΓ => (ih hΓ).2
  | posDiaI _ ih => exact fun hΓ => ih hΓ
  | wassDiaI _ ih => exact fun hΓ => ih hΓ
  | posDiaE _ ih => exact fun hΓ => ih hΓ
  | wassDiaE _ ih => exact fun hΓ => ih hΓ
  | mp _ _ _ _ ih₁ ih₂ => exact fun hΓ => ih₂ hΓ (ih₁ hΓ)
  | condI hs _ ih =>
    obtain rfl := pos_of hs
    exact fun hΓ => ih hΓ
  | condE hs _ ih =>
    obtain rfl := pos_of hs
    exact fun hΓ => ih hΓ
  | supCa _ _ ih₁ ih₂ => exact fun hΓ => ih₂ hΓ (ih₁ hΓ)
  | supInf Δ₁ Δ₂ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro hΓ
    refine ih₄ (cl_insert ?_ (ih₃ hΓ))
    rintro _ ⟨X, hX | hX, rfl⟩
    · exact ih₁ X hX hΓ
    · exact ih₂ X hX hΓ
  | supInfBot Δ₁ Δ₂ _ _ _ _ _ _ ih₁ ih₂ ih₃ ih₄ =>
    intro hΓ
    refine ih₄ (cl_insert ?_ (ih₃ hΓ))
    rintro _ ⟨X, hX | hX, rfl⟩
    · exact ih₁ X hX hΓ
    · exact ih₂ X hX hΓ
  | cp _ Δ Θ _ _ _ _ ih₁ ih₂ ih₃ =>
    intro hΓ hA
    refine ih₃ (cl_insert ?_ hA)
    rintro i (⟨X, hX, rfl⟩ | hi)
    · exact ih₁ X hX (cl_insert hΓ hA)
    · exact ih₂ i hi hΓ

/-- **Without the rules for conditional rejection the calculus is consistent.** So the
inconsistency is due to those rules, and the derivations above that avoid them are not
artefacts of it. -/
theorem positive_consistent (S : System) : ¬ (∅ : Set (Item α)) ⊢[S.positive] .bot :=
  fun h => sound_classical h rfl (fun _ => True) (fun i hi => absurd hi (Set.notMem_empty i))

end Multilateral.Cond
