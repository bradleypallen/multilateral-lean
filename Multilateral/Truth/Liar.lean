/-
Multilateral logic with a truth predicate: the truth rules and the Liar.

Source: *Reasoning with Attitude*, §7.2–7.4 (pp. 197–207).

As in the book, a Liar sentence is a sentence `l` together with the asserted material
equivalence `+(l ⊂⊃ ¬Tr⌜l⌝)`, which is used as a premiss.
-/
import Multilateral.Truth.Classical
import Multilateral.Truth.Models

namespace Multilateral.Truth

universe u

variable {α : Type u}

open Formula

/-- The premiss that makes `l` a Liar sentence: `+(l ⊂⊃ ¬Tr⌜l⌝)`. -/
def liar (l : Formula α) : SFormula α := ⊹(l ⇔ ∼Tr⌜l⌝)

namespace Deriv

variable {S : System} {s : Bool} {Γ : Set (SFormula α)} {A B l : Formula α}

/-! ### The truth rules (§7.2) -/

/-- Truth is bivalent (p. 199): from `+¬Tr⌜A⌝` infer `+Tr⌜¬A⌝`. -/
theorem bivalence (htr : S.tr.ok s = true) (h : Deriv S s Γ (⊹∼Tr⌜A⌝)) :
    Deriv S s Γ (⊹Tr⌜∼A⌝) :=
  posTrI htr (posNegI (negTrE htr (posNegE h)))

/-- (⊖TrI.), p. 199. -/
theorem wrejTrI (htr : S.tr.ok s = true) (h : Deriv S s Γ (⊖A)) : Deriv S s Γ (⊖Tr⌜A⌝) :=
  sr1 (weakRej (posTrE htr (hyp _ _)) (h.weaken_insert _))

/-- (⊖TrE.), p. 199. -/
theorem wrejTrE (htr : S.tr.ok s = true) (h : Deriv S s Γ (⊖Tr⌜A⌝)) : Deriv S s Γ (⊖A) :=
  sr1 (weakRej (posTrI htr (hyp _ _)) (h.weaken_insert _))

/-- (⊕TrI.), p. 199. -/
theorem wassTrI (htr : S.tr.ok s = true) (hw : S.wass.ok s = true)
    (h : Deriv S s Γ (⊕A)) : Deriv S s Γ (⊕Tr⌜A⌝) :=
  sr4 hw (weakAss hw (h.weaken_insert _) (negTrE htr (hyp _ _)))

/-- (⊕TrE.), p. 199. -/
theorem wassTrE (htr : S.tr.ok s = true) (hw : S.wass.ok s = true)
    (h : Deriv S s Γ (⊕Tr⌜A⌝)) : Deriv S s Γ (⊕A) :=
  sr4 hw (weakAss hw (h.weaken_insert _) (negTrI htr (hyp _ _)))

/-! ### The Liar (§7.3) -/

/-- Asserting the Liar is absurd (p. 200): `+l ⊢ +¬l`, and negation registers
incompatibility. Uses (+TrI.). -/
theorem liar_absurd (htr : S.tr.ok s = true) (hL : Deriv S s Γ (liar l))
    (h : Deriv S s Γ (⊹l)) : Deriv S s Γ .bot :=
  absurd_pos_posNeg (posTrI htr h) (iffMp hL h)

/-- Asserting the negation of the Liar is absurd (p. 200): `+¬l ⊢ +l`. Uses (−TrI.). -/
theorem liar_neg_absurd (htr : S.tr.ok s = true) (hL : Deriv S s Γ (liar l))
    (h : Deriv S s Γ (⊹∼l)) : Deriv S s Γ .bot :=
  strongRej (iffMpr hL (posNegI (negTrI htr (posNegE h)))) (posNegE h)

/-- The inference of p. 207: from `+(A ∨ B)` and `+Tr⌜¬B⌝` infer `+A`. The truth rule is
applied outside the classical step, as the book's second derivation does. -/
theorem disjSyll_tr (htr : S.tr.ok s = true) (h₁ : Deriv S s Γ (⊹(A ⋎ B)))
    (h₂ : Deriv S s Γ (⊹Tr⌜∼B⌝)) : Deriv S s Γ (⊹A) :=
  taut₂ (X' := (BML.Formula.atom A).or (.atom B)) (Y' := .neg (.atom B)) (Z' := .atom A)
    rfl rfl rfl h₁ (posTrE htr h₂) (by cpl)

end Deriv

open Deriv

/-- **The Liar Paradox** (§7.3, p. 200): if the truth rules may be used inside Smileian
reductio*, a Liar sentence yields absurdity. -/
theorem naive_liar_absurd (l : Formula α) :
    ({liar l} : Set (SFormula α)) ⊢[naiveTr] .bot := by
  have hneg : ({liar l} : Set (SFormula α)) ⊢[naiveTr] ⊟l :=
    sr1s (Δ := {liar l}) subset_rfl (StrongSet.singleton trivial)
      (liar_absurd rfl (ax (Or.inr rfl)) (hyp _ _))
  exact liar_neg_absurd rfl (ax rfl) (posNegI hneg)

/-! ### `BMLTr` (§7.4) -/

/-- In `BMLTr` the Liar is weakly rejected (p. 205). -/
theorem liar_wrej (l : Formula α) : ({liar l} : Set (SFormula α)) ⊢[bmlTr] ⊖l :=
  sr1 (liar_absurd rfl (ax (Or.inr rfl)) (hyp _ _))

/-- In `BMLTr` the negation of the Liar is weakly rejected (p. 205). -/
theorem liar_wrejNeg (l : Formula α) : ({liar l} : Set (SFormula α)) ⊢[bmlTr] ⊖∼l :=
  sr1 (liar_neg_absurd rfl (ax (Or.inr rfl)) (hyp _ _))

/-- A model with two points. Every atom is true at one point and false at the other, and
`Tr⌜p⌝` for an atom `p` is true exactly where `p` is false. So every atom is a Liar. -/
def liarSpec (α : Type u) : Spec Bool α where
  val := fun b _ => b = true
  quote := fun k A =>
    match k, A with
    | .tr, .atom _ => some (fun b => ¬ b = true)
    | _, _ => none

theorem cTr_liarSpec : CTr (liarSpec α).model := by
  refine Spec.cTr fun A f hq => ?_
  cases A with
  | atom p =>
    obtain rfl : (fun b : Bool => ¬ b = true) = f := Option.some.inj hq
    constructor
    · exact ⟨fun h => absurd (h false) (show ¬ (false = true) by decide),
        fun h => absurd rfl (h true)⟩
    · exact ⟨fun h => absurd (show (true = true) from rfl) (h true),
        fun h => absurd (show ¬ (false = true) by decide) (h false)⟩
  | neg A => cases hq
  | and A B => cases hq
  | dia A => cases hq
  | quote k A => cases hq

theorem sat_liar_liarSpec (p : α) : Sat (liarSpec α).model (liar (atom p)) := by
  intro b
  rw [ev_iff]
  show (b = true) ↔ ¬ ¬ (b = true)
  exact not_not.symm

/-- **`BMLTr` is consistent with the Liar** (p. 205): the Liar premisses for all atoms
together do not yield absurdity. -/
theorem liar_consistent : ¬ (Set.range fun p : α => liar (atom p)) ⊢[bmlTr] .bot := by
  refine not_deriv_bot_of_model (liarSpec α).model (admissible_bmlTr cTr_liarSpec) ?_
  rintro _ ⟨p, rfl⟩
  exact sat_liar_liarSpec p

/-- Weakly rejecting the Liar and weakly rejecting its negation are jointly consistent
(p. 205). -/
theorem liar_wrej_wrejNeg_consistent (p : α) :
    ¬ ({liar (atom p), ⊖(atom p), ⊖∼(atom p)} : Set (SFormula α)) ⊢[bmlTr] .bot := by
  refine not_deriv_bot_of_model (liarSpec α).model (admissible_bmlTr cTr_liarSpec) ?_
  rintro ψ (rfl | rfl | rfl)
  · exact sat_liar_liarSpec p
  · exact ⟨false, fun h => by cases h⟩
  · exact ⟨true, fun h => h rfl⟩

/-- Truth is not transparent in `BMLTr` (p. 206): `+Tr⌜p⌝ ⊢ +p`, but `+(Tr⌜p⌝ ⊃ p)` is not
a theorem, even without any Liar premiss. So conditional proof fails for derivations that
use a truth rule. -/
theorem tr_not_transparent (p : α) :
    ({⊹Tr⌜atom p⌝} : Set (SFormula α)) ⊢[bmlTr] ⊹(atom p) ∧
      ¬ (∅ : Set (SFormula α)) ⊢[bmlTr] ⊹(Tr⌜atom p⌝ ⇒ atom p) := by
  refine ⟨posTrE rfl (ax rfl), fun h => ?_⟩
  have h' := soundness h (liarSpec α).model (admissible_bmlTr cTr_liarSpec)
    (fun ψ hψ => absurd hψ (Set.notMem_empty ψ)) false
  rw [ev_imp] at h'
  have hp : (false = true) := h' (fun e => by cases e)
  cases hp

/-! ### Theorem 7.4.1 -/

/-- The model with one point at which `v` gives the atoms and truth is transparent. -/
def constSpec (v : α → Prop) : Spec PUnit.{1} α where
  val := fun _ => v

theorem ev_constSpec_ofBML (v : α → Prop) (B : BML.Formula α) (x : PUnit.{1}) :
    (constSpec v).ev (ofBML Formula.atom B) x ↔ B.eval v := by
  induction B with
  | atom p => exact Iff.rfl
  | neg B ih => exact not_congr ih
  | and B C ihB ihC => exact and_congr ihB ihC

/-- **Theorem 7.4.1** (p. 206): the logic of strong assertion of `BMLTr` validates exactly
the substitution instances of classically valid arguments. `Γ` and `A` are propositional;
the right-hand side quantifies over every substitution `σ` of sentences of `BMLTr` for
atoms. (As printed, the theorem takes `Γ` and `A` in the language of `BMLTr` and leaves
`σ` unbound.) -/
theorem classicality_tr (Γ : Set (BML.Formula α)) (A : BML.Formula α) :
    BML.CPLEntails Γ A ↔
      ∀ σ : α → Formula α, ((fun B => ⊹(ofBML σ B)) '' Γ) ⊢[bmlTr] ⊹(ofBML σ A) := by
  constructor
  · intro h σ
    refine (Deriv.of_bml σ ((BML.classicality Γ A).1 h) false).weaken ?_
    rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
    exact ⟨B, hB, rfl⟩
  · intro h v hv
    have hM : Admissible (constSpec v).model bmlTr :=
      admissible_bmlTr (Spec.cTr fun A f hq => by cases hq)
    have hs := soundness (h Formula.atom) (constSpec v).model hM (by
      rintro _ ⟨B, hB, rfl⟩
      exact fun x => ((constSpec v).ev_model _ x).2 ((ev_constSpec_ofBML v B x).2 (hv B hB)))
    exact (ev_constSpec_ofBML v A PUnit.unit).1
      (((constSpec v).ev_model _ PUnit.unit).1 (hs PUnit.unit))

end Multilateral.Truth
