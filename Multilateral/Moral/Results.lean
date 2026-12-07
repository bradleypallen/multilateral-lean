/-
Moral vocabulary (Chapter 5): the chapter's claims.

Source: *Reasoning with Attitude*, Chapter 5.

The chapter states its logical claims in prose. Each is proved here from the five rules of
§5.3, or refuted by a moral model.
-/
import Multilateral.Moral.Calculus

namespace Multilateral.Moral

open Multilateral.EML
open Multilateral.EML.Formula
open Multilateral.Expressive

universe u

variable {α β : Type u} {m : Mode} {Γ : Set (MItem α β)} {a l n : β}
  {A : Formula (Atom α β)}

/-! ### Two facts of EML used below -/

private theorem strongSet_pair {γ : Type u} {φ ψ : SFormula γ} (hφ : φ.Strong) (hψ : ψ.Strong) :
    EML.StrongSet {φ, ψ} := by
  rintro χ (rfl | rfl)
  exacts [hφ, hψ]

/-- Disjunctive syllogism in EML: `+(A ∨ B), +¬B ⊢ +A`. -/
private theorem ds {γ : Type u} {A B : Formula γ} :
    EML.Deriv m {⊹(A ⋎ B), ⊹∼B} (EML.Concl.sf (⊹A)) := by
  refine EML.Deriv.sr2s subset_rfl (strongSet_pair trivial trivial) ?_
  have h₁ : EML.Deriv .free (insert (⊟A) {⊹(A ⋎ B), ⊹∼B}) (EML.Concl.sf (⊹(∼A ⋏ ∼B))) :=
    EML.Deriv.andI (EML.Deriv.posNegI (EML.Deriv.hyp _ _)) (EML.Deriv.ax (Or.inr (Or.inr rfl)))
  have h₂ : EML.Deriv .free (insert (⊟A) {⊹(A ⋎ B), ⊹∼B}) (EML.Concl.sf (⊹∼(∼A ⋏ ∼B))) :=
    EML.Deriv.ax (Or.inr (Or.inl rfl))
  exact EML.Deriv.strongRej h₁ (EML.Deriv.posNegE h₂)

/-- In EML: `+A, +¬(A ∧ B) ⊢ +¬B`. -/
private theorem notRight {γ : Type u} {A B : Formula γ} :
    EML.Deriv m {⊹A, ⊹∼(A ⋏ B)} (EML.Concl.sf (⊹∼B)) := by
  refine EML.Deriv.posNegI (EML.Deriv.sr1s subset_rfl (strongSet_pair trivial trivial) ?_)
  have h₁ : EML.Deriv .free (insert (⊹B) {⊹A, ⊹∼(A ⋏ B)}) (EML.Concl.sf (⊹(A ⋏ B))) :=
    EML.Deriv.andI (EML.Deriv.ax (Or.inr (Or.inl rfl))) (EML.Deriv.hyp _ _)
  have h₂ : EML.Deriv .free (insert (⊹B) {⊹A, ⊹∼(A ⋏ B)}) (EML.Concl.sf (⊹∼(A ⋏ B))) :=
    EML.Deriv.ax (Or.inr (Or.inr rfl))
  exact EML.Deriv.strongRej h₁ (EML.Deriv.posNegE h₂)

/-! ### §5.3: what `¬wrong(l)` means (p. 151) -/

/-- "Let us consider its assertion, `+¬wrong(l)`. This entails `−wrong(l)`" (p. 151). -/
theorem rej_of_not_wrong (h : MDeriv m Γ ⌜⊹∼(wrong l)⌝) : MDeriv m Γ ⌜⊟wrong l⌝ :=
  Deriv.posNegE h

/-- "... which is inconsistent with `+wrong(l)`" (p. 151). The same derivation shows that
*Lying is wrong* and *Lying is not wrong* express incompatible attitudes: this is the
account of moral disagreement (p. 166). -/
theorem absurd_of_not_wrong_of_wrong (h₁ : MDeriv m Γ ⌜⊹∼(wrong l)⌝)
    (h₂ : MDeriv m Γ ⌜⊹wrong l⌝) : MAbsurd m Γ :=
  Deriv.strongRej h₂ (Deriv.posNegE h₁)

/-- "... and hence also with `☹l`" (p. 151, where `☹m` is printed for `☹l`). So if *Lying
is not wrong* is in the common ground, lying cannot be in the negative moral common ground
(p. 153). -/
theorem absurd_of_not_wrong_of_boo (h₁ : MDeriv m Γ ⌜⊹∼(wrong l)⌝)
    (h₂ : MDeriv m Γ (boo l)) : MAbsurd m Γ :=
  Deriv.strongRej (wrongI h₂) (Deriv.posNegE h₁)

/-- Tolerance needs no primitive: the attitude expressed by `−wrong(l)` is already
incompatible with disapproval of `l` (p. 151). -/
theorem absurd_of_tolerance_of_boo (h₁ : MDeriv m Γ ⌜⊟wrong l⌝) (h₂ : MDeriv m Γ (boo l)) :
    MAbsurd m Γ :=
  Deriv.strongRej (wrongI h₂) h₁

/-- "the assertion of *Lying might not be wrong* ... only entails the *weak* rejection of
*Lying is wrong*" (p. 151): it does entail the weak rejection. -/
theorem wrej_of_might_not_wrong (h : Γ ⊢ᵐ ⌜⊹◇∼(wrong l)⌝) : Γ ⊢ᵐ ⌜⊖wrong l⌝ :=
  Deriv.eml (Δ := {⊹◇∼(wrong l)}) (by rintro ψ rfl; exact h)
    (EML.Deriv.posDiaNegE (EML.Deriv.ax rfl))

/-! ### §5.3: embedding under other connectives (pp. 153–156) -/

/-- Disjunctive syllogism with a moral disjunct (p. 153): from *Lying is wrong or grass is
green* and *Grass is not green*, lying is wrong; so one is committed to disapproving of
lying. -/
theorem disjunctive_syllogism (h₁ : MDeriv m Γ ⌜⊹(wrong l ⋎ A)⌝) (h₂ : MDeriv m Γ ⌜⊹∼A⌝) :
    MDeriv m Γ (boo l) :=
  wrongE (Deriv.eml (Δ := {⊹(wrong l ⋎ A), ⊹∼A}) (by rintro ψ (rfl | rfl); exacts [h₁, h₂]) ds)

/-- Inference (7), p. 155: from *If lying is wrong, liars go to hell* and *Lying? Boo!*
infer *Do liars go to hell? Yes!* No principle coordinating belief and disapproval is
needed beyond the rules for `wrong`. The derivation uses no `◇`-elimination, so it is
available in every mode: Herman's inference is as valid as Edgar's (p. 161). -/
theorem boo_modus_ponens (h₁ : MDeriv m Γ ⌜⊹(wrong l ⇒ A)⌝) (h₂ : MDeriv m Γ (boo l)) :
    MDeriv m Γ ⌜⊹A⌝ :=
  Deriv.eml (Δ := {⊹(wrong l ⇒ A), ⊹wrong l}) (by rintro ψ (rfl | rfl); exacts [h₁, wrongI h₂])
    (EML.Deriv.impE (EML.Deriv.ax (Or.inl rfl)) (EML.Deriv.ax (Or.inr rfl)))

/-- Edgar's inference (9), p. 160: *If lying is wrong, the souls of liars will be punished*,
*Lying is wrong*, so *the souls of liars will be punished*. It is available in every mode,
in particular without `◇`-eliminations: "the inference preserves evidence" (p. 161). -/
theorem edgar (h₁ : MDeriv m Γ ⌜⊹(wrong l ⇒ A)⌝) (h₂ : MDeriv m Γ ⌜⊹wrong l⌝) :
    MDeriv m Γ ⌜⊹A⌝ :=
  Deriv.eml (Δ := {⊹(wrong l ⇒ A), ⊹wrong l}) (by rintro ψ (rfl | rfl); exacts [h₁, h₂])
    (EML.Deriv.impE (EML.Deriv.ax (Or.inl rfl)) (EML.Deriv.ax (Or.inr rfl)))

/-- *Lying is wrong and lying is right* is inconsistent (p. 156): "Using the elimination
rules for right and wrong, the AD-Inconsistency rule immediately allows one to infer an
absurdity." -/
theorem absurd_of_wrong_of_right (h₁ : MDeriv m Γ ⌜⊹wrong a⌝) (h₂ : MDeriv m Γ ⌜⊹right a⌝) :
    MAbsurd m Γ :=
  adInconsistency (rightE h₂) (wrongE h₁)

/-! ### Consequences of allowing the moral rules in starred subderivations

The next three results use a moral rule inside a starred subderivation. They hold on the
reading adopted here and are not stated in the book. -/

/-- *Nothing is both wrong and right* is a theorem: `⊢ +¬(wrong(a) ∧ right(a))`. -/
theorem not_wrong_and_right : MDeriv m Γ ⌜⊹∼(wrong a ⋏ right a)⌝ := by
  refine Deriv.posNegI (Deriv.sr1s (Set.empty_subset Γ) StrongSet.empty ?_)
  exact adInconsistency (rightE (Deriv.andE2 (Deriv.hyp _ _)))
    (wrongE (Deriv.andE1 (Deriv.hyp _ _)))

/-- What is wrong is not right: `+wrong(a) ⊢ +¬right(a)`. -/
theorem not_right_of_wrong (h : MDeriv m Γ ⌜⊹wrong a⌝) : MDeriv m Γ ⌜⊹∼(right a)⌝ :=
  Deriv.eml (Δ := {⊹wrong a, ⊹∼(wrong a ⋏ right a)})
    (by rintro ψ (rfl | rfl); exacts [h, not_wrong_and_right]) notRight

/-- *It might be that lying is both wrong and right* is absurd. -/
theorem absurd_of_might_wrong_and_right (h : Γ ⊢ᵐ ⌜⊹◇(wrong a ⋏ right a)⌝) : Γ ⊢ᵐ⊥ :=
  Deriv.trans_bot (Δ := {⊹◇(wrong a ⋏ right a), ⊹∼(wrong a ⋏ right a)})
    (by rintro ψ (rfl | rfl); exacts [h, not_wrong_and_right])
    (EML.Deriv.absurd_of_posDia_posNeg (EML.Deriv.ax (Or.inl rfl)) (EML.Deriv.ax (Or.inr rfl)))

/-! ### Countermodels -/

/-- Two points: at one every act is wrong, at the other none is. No act is right. -/
private def sometimes (α β : Type u) : Bool → Valuation (Atom α β) :=
  fun b p => b = true ∧ ∃ a, p = Atom.wrong a

private theorem admissible_sometimes : Admissible (sometimes α β) := by
  rintro x a ⟨_, _, b, hb⟩
  cases hb

/-- One point, at which no act is wrong and none is right. -/
private def never (α β : Type u) : Unit → Valuation (Atom α β) := fun _ _ => False

private theorem admissible_never : Admissible (never α β) := fun _ _ h => h.1

/-- One point, at which every act is wrong and none is right. -/
private def always (α β : Type u) : Unit → Valuation (Atom α β) :=
  fun _ p => ∃ a, p = Atom.wrong a

private theorem admissible_always : Admissible (always α β) := by
  rintro x a ⟨_, b, hb⟩
  cases hb

/-- The rules for moral vocabulary are consistent. -/
theorem consistent_empty : Consistent theory (∅ : Set (MItem α β)) :=
  consistent_of_model (never α β) admissible_never fun _ h => absurd h (Set.notMem_empty _)

/-- "the assertion of *Lying might not be wrong* ... only entails the *weak* rejection of
*Lying is wrong*" (p. 151): it does not entail the strong rejection. -/
theorem not_rej_of_might_not_wrong (l : β) :
    ¬ (({⌜⊹◇∼(wrong l)⌝} : Set (MItem α β)) ⊢ᵐ ⌜⊟wrong l⌝) := by
  intro h
  have hs := soundness h (sometimes α β) admissible_sometimes (by
    rintro ψ rfl
    exact fun _ => ⟨false, fun h => Bool.false_ne_true h.1⟩)
  exact hs true ⟨rfl, l, rfl⟩

/-- No collapse of *might be wrong* into *is wrong* (pp. 158–159): `+◇wrong(l) ⊬ +wrong(l)`.
This is the New New Negation Problem that Schroeder's account faces, where *Lying might be
wrong* expresses the same attitude as *Lying is wrong*. -/
theorem not_wrong_of_might_wrong (l : β) :
    ¬ (({⌜⊹◇(wrong l)⌝} : Set (MItem α β)) ⊢ᵐ ⌜⊹wrong l⌝) := by
  intro h
  have hs := soundness h (sometimes α β) admissible_sometimes (by
    rintro ψ rfl
    exact fun _ => ⟨true, rfl, l, rfl⟩)
  exact Bool.false_ne_true (hs false).1

/-- One can withhold judgement about an act by weakly rejecting both that it is wrong and
that it is not wrong (p. 157–158): the two weak rejections are jointly consistent. -/
theorem withhold_consistent (a : β) :
    Consistent theory ({⌜⊖wrong a⌝, ⌜⊖∼(wrong a)⌝} : Set (MItem α β)) :=
  consistent_of_model (sometimes α β) admissible_sometimes (by
    rintro ψ (rfl | rfl)
    · exact ⟨false, fun h => Bool.false_ne_true h.1⟩
    · exact ⟨true, fun h => h ⟨rfl, a, rfl⟩⟩)

/-- There is no reductio for approval and disapproval (p. 155): disapproval of `a` is absurd
given `+¬wrong(a)`, but approval of `a` does not follow. -/
theorem no_reductio (a : β) :
    (({boo a, ⌜⊹∼(wrong a)⌝} : Set (MItem α β)) ⊢ᵐ⊥) ∧
      ¬ (({⌜⊹∼(wrong a)⌝} : Set (MItem α β)) ⊢ᵐ hurrah a) := by
  refine ⟨absurd_of_not_wrong_of_boo (Deriv.ax (Or.inr rfl)) (Deriv.ax (Or.inl rfl)), ?_⟩
  intro h
  have hs := soundness h (never α β) admissible_never (by
    rintro ψ rfl
    exact fun _ h => h)
  exact hs ()

/-- What is not wrong need not be right: `+¬wrong(a) ⊬ +right(a)`. -/
theorem not_right_of_not_wrong (a : β) :
    ¬ (({⌜⊹∼(wrong a)⌝} : Set (MItem α β)) ⊢ᵐ ⌜⊹right a⌝) := by
  intro h
  have hs := soundness h (never α β) admissible_never (by
    rintro ψ rfl
    exact fun _ h => h)
  exact hs ()

/-! ### §5.1: the places for negation (pp. 141–142)

Write `l` for lying and `n` for not lying. (1b) is `¬wrong(l)`, (2a) is `wrong(n)` and (2b)
is `¬wrong(n)`. "It is a mistake to equate (1b) with (2a), since (2a) is inconsistent with
(2b), whereas (1b) is not." -/

/-- (2a) is inconsistent with (2b). -/
theorem absurd_2a_2b (n : β) : ({⌜⊹wrong n⌝, ⌜⊹∼(wrong n)⌝} : Set (MItem α β)) ⊢ᵐ⊥ :=
  absurd_of_not_wrong_of_wrong (Deriv.ax (Or.inr rfl)) (Deriv.ax (Or.inl rfl))

/-- (1b) is consistent with (2b). -/
theorem consistent_1b_2b (l n : β) :
    Consistent theory ({⌜⊹∼(wrong l)⌝, ⌜⊹∼(wrong n)⌝} : Set (MItem α β)) :=
  consistent_of_model (never α β) admissible_never (by
    rintro ψ (rfl | rfl) <;> exact fun _ h => h)

/-- (1b) and (2a) are not equivalent: neither entails the other. -/
theorem not_equiv_1b_2a (l n : β) :
    ¬ (({⌜⊹∼(wrong l)⌝} : Set (MItem α β)) ⊢ᵐ ⌜⊹wrong n⌝) ∧
      ¬ (({⌜⊹wrong n⌝} : Set (MItem α β)) ⊢ᵐ ⌜⊹∼(wrong l)⌝) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hs := soundness h (never α β) admissible_never (by
      rintro ψ rfl
      exact fun _ h => h)
    exact hs ()
  · have hs := soundness h (always α β) admissible_always (by
      rintro ψ rfl
      exact fun _ => ⟨n, rfl⟩)
    exact hs () ⟨l, rfl⟩

end Multilateral.Moral
