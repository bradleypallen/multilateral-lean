/-
Attitudes (Chapter 6): the claims of Chapters 5 and 6 about attitude ascriptions.

Source: *Reasoning with Attitude*, §5.1, §5.6, §5.7 and Chapter 6.
-/
import Multilateral.Attitudes.Calculus

namespace Multilateral.Attitudes

open Multilateral.EML
open Multilateral.EML.Formula
open Multilateral.Expressive

universe u

variable {α β σ : Type u} {b : Bool} {m : Mode} {Γ : Set (AItem α β σ)} {a l n : β} {s j : σ}
  {x : Expr (Sentence α β σ) β} {A B : Sentence α β σ}

/-! ### Facts of EML used below -/

private theorem strongSet_singleton {γ : Type u} {φ : SFormula γ} (hφ : φ.Strong) :
    EML.StrongSet {φ} := by
  rintro χ rfl
  exact hφ

private theorem strongSet_pair {γ : Type u} {φ ψ : SFormula γ} (hφ : φ.Strong) (hψ : ψ.Strong) :
    EML.StrongSet {φ, ψ} := by
  rintro χ (rfl | rfl)
  exacts [hφ, hψ]

/-- Modus tollens in EML: `+(A ⊃ B), −B ⊢ −A`. -/
private theorem mt {γ : Type u} {A B : Formula γ} :
    EML.Deriv m {⊹(A ⇒ B), ⊟B} (EML.Concl.sf (⊟A)) := by
  refine EML.Deriv.sr1s subset_rfl (strongSet_pair trivial trivial) ?_
  exact EML.Deriv.strongRej
    (EML.Deriv.impE (EML.Deriv.ax (Or.inr (Or.inl rfl))) (EML.Deriv.hyp _ _))
    (EML.Deriv.ax (Or.inr (Or.inr rfl)))

/-- In EML: `+B ⊢ +(A ⊃ B)`. -/
private theorem imp_of_consequent {γ : Type u} {A B : Formula γ} :
    EML.Deriv m {⊹B} (EML.Concl.sf (⊹(A ⇒ B))) :=
  EML.Deriv.impI subset_rfl (strongSet_singleton trivial) (EML.Deriv.ax (Or.inr rfl))

/-- In EML: `+¬A ⊢ +(A ⊃ B)`. -/
private theorem imp_of_not_antecedent {γ : Type u} {A B : Formula γ} :
    EML.Deriv m {⊹∼A} (EML.Concl.sf (⊹(A ⇒ B))) := by
  have h : EML.Deriv .free (insert (⊹A) {⊹∼A}) EML.Concl.bot :=
    EML.Deriv.strongRej (EML.Deriv.hyp _ _) (EML.Deriv.posNegE (EML.Deriv.ax (Or.inr rfl)))
  exact EML.Deriv.impI subset_rfl (strongSet_singleton trivial) (h.exFalso _)

/-! ### §6.4: having an attitude (p. 185) -/

/-- `⊢ +(S has the attitude ⊃ S x-es)`. -/
theorem has_imp_asc : ADeriv b m Γ ⌜⊹(hasAttitude s x ⇒ ascribes s x)⌝ := by
  refine Deriv.posNegI (Deriv.sr1s (Set.empty_subset Γ) StrongSet.empty ?_)
  exact Deriv.strongRej (hasE (Deriv.andE1 (Deriv.hyp _ _)))
    (Deriv.posNegE (Deriv.andE2 (Deriv.hyp _ _)))

/-- `⊢ +(S x-es ⊃ S has the attitude)`. -/
theorem asc_imp_has : ADeriv b m Γ ⌜⊹(ascribes s x ⇒ hasAttitude s x)⌝ := by
  refine Deriv.posNegI (Deriv.sr1s (Set.empty_subset Γ) StrongSet.empty ?_)
  exact Deriv.strongRej (hasI (Deriv.andE1 (Deriv.hyp _ _)))
    (Deriv.posNegE (Deriv.andE2 (Deriv.hyp _ _)))

/-- "and similarly for strong rejection" (p. 185): from the rejection of the ascription to
the rejection of having the attitude. The book takes this as a rule; here it follows from
the rule for strong assertion. -/
theorem rejHas_of_rejAsc (h : ADeriv b m Γ ⌜⊟ascribes s x⌝) :
    ADeriv b m Γ ⌜⊟hasAttitude s x⌝ :=
  Deriv.eml (Δ := {⊹(hasAttitude s x ⇒ ascribes s x), ⊟ascribes s x})
    (by rintro ψ (rfl | rfl); exacts [has_imp_asc, h]) mt

/-- From the rejection of having the attitude to the rejection of the ascription. -/
theorem rejAsc_of_rejHas (h : ADeriv b m Γ ⌜⊟hasAttitude s x⌝) :
    ADeriv b m Γ ⌜⊟ascribes s x⌝ :=
  Deriv.eml (Δ := {⊹(ascribes s x ⇒ hasAttitude s x), ⊟hasAttitude s x})
    (by rintro ψ (rfl | rfl); exacts [asc_imp_has, h]) mt

/-! ### §6.2 and §6.3: derivations -/

/-- Regret towards a sentence one strongly rejects is absurd (from p. 178). -/
theorem absurd_of_regret_of_rej (h₁ : ADeriv b m Γ (own .regret A)) (h₂ : ADeriv b m Γ ⌜⊟A⌝) :
    AAbsurd b m Γ :=
  Deriv.strongRej (belief_of_regret h₁) h₂

/-- The Moorean speaker (p. 183): someone observed to assert `A` who is also said not to
believe `A`. The observation suffices to infer the belief ascription, which is then
rejected. -/
theorem absurd_of_observed_of_not_believes (h₁ : ADeriv b m Γ (observed s (.force .pos A)))
    (h₂ : ADeriv b m Γ ⌜⊹∼(believes s A)⌝) : AAbsurd b m Γ :=
  Deriv.strongRej (ascI h₁) (Deriv.posNegE h₂)

/-- The moral analogue (p. 164): someone observed to boo lying who is also said not to
disapprove of lying. -/
theorem absurd_of_observed_boo_of_not_disapproves (h₁ : ADeriv b m Γ (observed s (.dis l)))
    (h₂ : ADeriv b m Γ ⌜⊹∼(disapproves s l)⌝) : AAbsurd b m Γ :=
  Deriv.strongRej (ascI h₁) (Deriv.posNegE h₂)

/-! ### The principle for desire, read strictly

"from the belief expression towards a conditional and the expression of desire towards its
consequent one can infer a commitment to expressing desire towards its antecedent" (p. 178).
The book says this holds "all things being equal". Read strictly and with the material
conditional it would make desire spread to every sentence. -/

/-- If one desires something one asserts, one is committed to desiring everything. -/
theorem desire_of_assert (A : Sentence α β σ) (h₁ : ADeriv true m Γ (own .desire B))
    (h₂ : ADeriv true m Γ ⌜⊹B⌝) : ADeriv true m Γ (own .desire A) := by
  have h : ADeriv true m Γ ⌜⊹(A ⇒ B)⌝ :=
    Deriv.eml (Δ := {⊹B}) (by rintro ψ rfl; exact h₂) imp_of_consequent
  exact Deriv.thy (T := theory true) (Rule.desire A B) h h₁

/-- If one desires anything, one is committed to desiring whatever one denies. -/
theorem desire_of_denial (h₁ : ADeriv true m Γ (own .desire B)) (h₂ : ADeriv true m Γ ⌜⊹∼A⌝) :
    ADeriv true m Γ (own .desire A) := by
  have h : ADeriv true m Γ ⌜⊹(A ⇒ B)⌝ :=
    Deriv.eml (Δ := {⊹∼A}) (by rintro ψ rfl; exact h₂) imp_of_not_antecedent
  exact Deriv.thy (T := theory true) (Rule.desire A B) h h₁

/-! ### Countermodels -/

/-- A one-point model: `D` gives the true descriptive atoms, `W` the wrong acts and `B` the
true ascriptions. No act is right. -/
private def val (D : α → Prop) (W : β → Prop) (B : σ → Expr (Sentence α β σ) β → Prop) :
    Unit → Valuation (Atom α β σ)
  | _, .desc p => D p
  | _, .wrong a => W a
  | _, .right _ => False
  | _, .asc s e => B s e
  | _, .has s e => B s e

/-- None of the speaker's own expressions of hope, fear, desire or regret is in force. -/
private def none (α β σ : Type u) : Kind → Sentence α β σ → Prop := fun _ _ => False

private theorem admissible_val (D : α → Prop) (W : β → Prop)
    (B : σ → Expr (Sentence α β σ) β → Prop) : Admissible (val D W B) (none α β σ) :=
  ⟨fun _ _ h => h.2, fun _ _ _ => Iff.rfl, fun _ h => h.1, fun _ h => h.elim⟩

/-- The rules for attitudes are consistent. -/
theorem consistent_empty : Consistent (theory false) (∅ : Set (AItem α β σ)) :=
  consistent_of_model (val (fun _ => False) (fun _ => False) (fun _ _ => False)) _
    (admissible_val _ _ _) fun _ h => absurd h (Set.notMem_empty _)

/-- "This does not mean that the inference from `+A` to `+B_S A` ... is valid" (p. 182):
asserting a sentence does not entail that anyone, the speaker included, believes it. -/
theorem not_believes_of_assert (s : σ) (p : α) :
    ¬ (({⌜⊹atom (Atom.desc p)⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹believes s (atom (Atom.desc p))⌝) := by
  intro h
  exact soundness h (val (fun _ => True) (fun _ => False) (fun _ _ => False)) _
    (admissible_val _ _ _) (by rintro ψ rfl; exact fun _ => trivial) ()

/-- Nor does a belief ascription entail what is believed. -/
theorem not_assert_of_believes (s : σ) (p : α) :
    ¬ (({⌜⊹believes s (atom (Atom.desc p))⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹atom (Atom.desc p)⌝) := by
  intro h
  exact soundness h (val (fun _ => False) (fun _ => False) (fun _ _ => True)) _
    (admissible_val _ _ _) (by rintro ψ rfl; exact fun _ => trivial) ()

/-- The Moorean sentence *It is raining and I do not believe that it is* is "pragmatically
incoherent, although not inconsistent" (p. 183): its assertion is consistent. -/
theorem moorean_consistent (s : σ) (p : α) :
    Consistent (theory false)
      ({⌜⊹(atom (Atom.desc p) ⋏ ∼(believes s (atom (Atom.desc p))))⌝} : Set (AItem α β σ)) :=
  consistent_of_model (val (fun _ => True) (fun _ => False) (fun _ _ => False)) _
    (admissible_val _ _ _) (by rintro ψ rfl; exact fun _ => ⟨trivial, fun h => h⟩)

/-- Expressing hope is not ascribing hope to anyone: "Hopefully" does not entail *S hopes
that A*. -/
theorem not_hopes_of_hope (s : σ) (A : Sentence α β σ) :
    ¬ (({own .hope A} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹hopes s A⌝) := by
  intro h
  have hV : Admissible (val (σ := σ) (fun _ : α => False) (fun _ : β => False) (fun _ _ => False))
      (fun k _ => k = Kind.hope) :=
    ⟨fun _ _ h => h.2, fun _ _ _ => Iff.rfl, fun _ h => (by cases h.2), fun _ h => (by cases h)⟩
  exact soundness h _ _ hV (by rintro ψ rfl; exact fun _ => rfl) ()

/-- The amoralist is not a conceptual impossibility (p. 171): that Joyce believes that lying
is wrong and does not disapprove of lying is consistent. -/
theorem amoralist_consistent (j : σ) (l : β) :
    Consistent (theory false)
      ({⌜⊹believes j (wrong l)⌝, ⌜⊹∼(disapproves j l)⌝} : Set (AItem α β σ)) :=
  consistent_of_model
    (val (fun _ => False) (fun _ => False) (fun _ e => e = Expr.force Sign.pos (wrong l))) _
    (admissible_val _ _ _) (by
      rintro ψ (rfl | rfl)
      · exact fun _ => rfl
      · exact fun _ h => by cases h)

/-- Woods's moral Moorean sentence (10), *Lying is wrong, but I don't disapprove of it*
(p. 163), is consistent. -/
theorem moral_moorean_consistent (s : σ) (l : β) :
    Consistent (theory false)
      ({⌜⊹(wrong l ⋏ ∼(disapproves s l))⌝} : Set (AItem α β σ)) :=
  consistent_of_model (val (fun _ => False) (fun _ => True) (fun _ _ => False)) _
    (admissible_val _ _ _) (by rintro ψ rfl; exact fun _ => ⟨trivial, fun h => h⟩)

/-- So is (12), *Boo lying! But I do not disapprove of lying* (p. 164). The book counts it
as incoherent in the way of a Moorean sentence, and so as consistent. -/
theorem boo_moorean_consistent (s : σ) (l : β) :
    Consistent (theory false) ({boo l, ⌜⊹∼(disapproves s l)⌝} : Set (AItem α β σ)) :=
  consistent_of_model (val (fun _ => False) (fun _ => True) (fun _ _ => False)) _
    (admissible_val _ _ _) (by
      rintro ψ (rfl | rfl)
      · exact fun _ => trivial
      · exact fun _ h => h)

/-! ### §5.1: Unwin's three places for negation (p. 142)

In *Jane does (not) think that (not) lying is (not) wrong* "one can insert up to three
negations, and no two choices should be equivocated". With `l` for lying and `n` for not
lying, the four sentences of (3) are

* (3a) `¬B_j wrong(l)`: Jane does not think that lying is wrong;
* (3b) `B_j ¬wrong(l)`: Jane thinks that lying is not wrong;
* (3c) `B_j wrong(l)`: Jane thinks that lying is wrong;
* (3d) `B_j wrong(n)`: Jane thinks that not lying is wrong.

No two are equivalent: for each pair, one does not entail the other. -/

/-- No two of (3a)–(3d) are equivalent. -/
theorem unwin (j : σ) {l n : β} (hne : l ≠ n) :
    ¬ (({⌜⊹∼(believes j (wrong l))⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹believes j (∼(wrong l))⌝) ∧
    ¬ (({⌜⊹∼(believes j (wrong l))⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹believes j (wrong l)⌝) ∧
    ¬ (({⌜⊹∼(believes j (wrong l))⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹believes j (wrong n)⌝) ∧
    ¬ (({⌜⊹believes j (∼(wrong l))⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹believes j (wrong l)⌝) ∧
    ¬ (({⌜⊹believes j (∼(wrong l))⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹believes j (wrong n)⌝) ∧
    ¬ (({⌜⊹believes j (wrong l)⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹believes j (wrong n)⌝) := by
  -- Jane has no beliefs.
  have m₀ : ∀ {C : Sentence α β σ},
      ¬ (({⌜⊹∼(believes j (wrong l))⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹believes j C⌝) := by
    intro C h
    exact soundness h (val (fun _ => False) (fun _ => False) (fun _ _ => False)) _
      (admissible_val _ _ _) (by rintro ψ rfl; exact fun _ h => h) ()
  -- Jane's only belief is that lying is not wrong.
  have m₁ : ∀ {C : Sentence α β σ}, C ≠ ∼(wrong l) →
      ¬ (({⌜⊹believes j (∼(wrong l))⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹believes j C⌝) := by
    intro C hC h
    have hs := soundness h
      (val (fun _ => False) (fun _ => False) (fun _ e => e = Expr.force Sign.pos (∼(wrong l)))) _
      (admissible_val _ _ _) (by rintro ψ rfl; exact fun _ => rfl) ()
    exact hC (Expr.force.inj hs).2
  -- Jane's only belief is that lying is wrong.
  have m₂ : ¬ (({⌜⊹believes j (wrong l)⌝} : Set (AItem α β σ)) ⊢ᵃ ⌜⊹believes j (wrong n)⌝) := by
    intro h
    have hs := soundness h
      (val (fun _ => False) (fun _ => False) (fun _ e => e = Expr.force Sign.pos (wrong l))) _
      (admissible_val _ _ _) (by rintro ψ rfl; exact fun _ => rfl) ()
    have h₁ : (wrong n : Sentence α β σ) = wrong l := (Expr.force.inj hs).2
    exact hne (Atom.wrong.inj (Formula.atom.inj h₁)).symm
  exact ⟨m₀, m₀, m₀, m₁ (fun h => by cases h), m₁ (fun h => by cases h), m₂⟩

end Multilateral.Attitudes
