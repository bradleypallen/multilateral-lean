/-
Multilateral logic with a truth predicate: revenge paradoxes.

Source: *Reasoning with Attitude*, §7.6 (classical recapture) and §7.7 (rejectability),
pp. 210–217.
-/
import Multilateral.Truth.Liar

namespace Multilateral.Truth

universe u

variable {α : Type u}

open Formula Deriv

/-! ### Classical recapture and paradoxicality (§7.6) -/

/-- The premiss for the revenge sentence of Murzi and Rossi: `+(p ⊂⊃ (Tr⌜p⌝ ⊃ Par⌜p⌝))`. -/
def revenge (p : Formula α) : SFormula α := ⊹(p ⇔ (Tr⌜p⌝ ⇒ Par⌜p⌝))

section

variable {S : System} {s : Bool} {Γ : Set (SFormula α)} {p : Formula α}

/-- Step 1 (p. 212): `+p` follows classically from `+(p ⊂⊃ Tr⌜p⌝)`. -/
theorem revenge_step1 (hP : Deriv S s Γ (revenge p)) (h : Deriv S s Γ (⊹(p ⇔ Tr⌜p⌝))) :
    Deriv S s Γ (⊹p) :=
  taut₂ (X' := biff (.atom p) ((BML.Formula.atom Tr⌜p⌝).imp (.atom Par⌜p⌝)))
    (Y' := biff (.atom p) (.atom Tr⌜p⌝)) (Z' := .atom p) rfl rfl rfl hP h (by cpl)

/-- Step 3 (p. 212): asserting `Par⌜p⌝` is absurd. Uses (+TrI.) and (+ParE.), outside any
starred subderivation. -/
theorem revenge_par_absurd (htr : S.tr.ok s = true) (hpar : S.par.ok s = true)
    (hP : Deriv S s Γ (revenge p)) (h : Deriv S s Γ (⊹Par⌜p⌝)) : Deriv S s Γ .bot := by
  have hp : Deriv S s Γ (⊹p) :=
    taut₂ (X' := biff (.atom p) ((BML.Formula.atom Tr⌜p⌝).imp (.atom Par⌜p⌝)))
      (Y' := .atom Par⌜p⌝) (Z' := .atom p) rfl rfl rfl hP h (by cpl)
  exact parE hpar h (iffI hp (posTrI htr hp))

end

/-- Step 2 (p. 212): if (+ParE.) may be used inside the starred subderivation of
(+ParI.), then `+Par⌜p⌝` is derivable. -/
theorem naive_revenge_par (p : Formula α) :
    ({revenge p} : Set (SFormula α)) ⊢[bmlTrParNaive] ⊹Par⌜p⌝ := by
  refine parI rfl (Δ := {revenge p}) subset_rfl (StrongSet.singleton trivial) ?_
  have hI : Deriv bmlTrParNaive true (insert (⊹(p ⇔ Tr⌜p⌝)) {revenge p}) (⊹(p ⇔ Tr⌜p⌝)) :=
    hyp _ _
  have hP : Deriv bmlTrParNaive true (insert (⊹(p ⇔ Tr⌜p⌝)) {revenge p}) (revenge p) :=
    ax (Or.inr rfl)
  have hPar : Deriv bmlTrParNaive true (insert (⊹(p ⇔ Tr⌜p⌝)) {revenge p}) (⊹Par⌜p⌝) :=
    taut₂ (X' := biff (.atom p) ((BML.Formula.atom Tr⌜p⌝).imp (.atom Par⌜p⌝)))
      (Y' := biff (.atom p) (.atom Tr⌜p⌝)) (Z' := .atom Par⌜p⌝) rfl rfl rfl hP hI (by cpl)
  exact parE rfl hPar hI

/-- **The classical recapture paradox** (§7.6, p. 212): with the paradoxicality rules
allowed inside starred subderivations, the revenge sentence yields absurdity. -/
theorem naive_revenge_absurd (p : Formula α) :
    ({revenge p} : Set (SFormula α)) ⊢[bmlTrParNaive] .bot :=
  revenge_par_absurd rfl rfl (ax rfl) (naive_revenge_par p)

/-- Lois's reasoning (p. 213): with the paradoxicality rules excluded from starred
subderivations, the Liar is still provably paradoxical. The subderivation uses neither
truth rules nor paradoxicality rules. -/
theorem liar_par (l : Formula α) : ({liar l} : Set (SFormula α)) ⊢[bmlTrPar] ⊹Par⌜l⌝ := by
  refine parI rfl (Δ := {liar l}) subset_rfl (StrongSet.singleton trivial) ?_
  have hI : Deriv bmlTrPar true (insert (⊹(l ⇔ Tr⌜l⌝)) {liar l}) (⊹(l ⇔ Tr⌜l⌝)) := hyp _ _
  have hL : Deriv bmlTrPar true (insert (⊹(l ⇔ Tr⌜l⌝)) {liar l}) (liar l) := ax (Or.inr rfl)
  exact tautBot₂ (X' := biff (.atom l) (.neg (.atom Tr⌜l⌝)))
    (Y' := biff (.atom l) (.atom Tr⌜l⌝)) rfl rfl hL hI (by cpl)

/-- With the restriction in place, `⊖Par⌜p⌝` is a theorem for the revenge sentence
(p. 214). -/
theorem revenge_wrej_par (p : Formula α) :
    ({revenge p} : Set (SFormula α)) ⊢[bmlTrPar] ⊖Par⌜p⌝ :=
  sr1 (revenge_par_absurd rfl rfl (ax (Or.inr rfl)) (hyp _ _))

/-- A model with three points for the revenge sentence. For every atom `p`:
`p` is true at points 0 and 1, `Tr⌜p⌝` at points 0 and 2, and `Par⌜p⌝` at point 0 only. -/
def revengeSpec (α : Type u) : Spec (Fin 3) α where
  val := fun x _ => x ≠ 2
  quote := fun k A =>
    match k, A with
    | .tr, .atom _ => some (fun x => x ≠ 1)
    | .par, .atom _ => some (fun x => x = 0)
    | _, _ => none

theorem cTr_revengeSpec : CTr (revengeSpec α).model := by
  refine Spec.cTr fun A f hq => ?_
  cases A with
  | atom p =>
    obtain rfl : (fun x : Fin 3 => x ≠ 1) = f := Option.some.inj hq
    show ((∀ x : Fin 3, x ≠ 2) ↔ ∀ x : Fin 3, x ≠ 1) ∧
      ((∀ x : Fin 3, ¬ x ≠ 2) ↔ ∀ x : Fin 3, ¬ x ≠ 1)
    decide
  | neg A => cases hq
  | and A B => cases hq
  | dia A => cases hq
  | quote k A => cases hq

theorem cPar_revengeSpec : CPar (revengeSpec α).model := by
  intro A
  cases A with
  | atom p =>
    show ((∀ x : Fin 3, ¬ (x ≠ 2 ↔ x ≠ 1)) → ∀ x : Fin 3, x = 0) ∧
      ¬ ((∀ x : Fin 3, x = 0) ∧ ∀ x : Fin 3, (x ≠ 2 ↔ x ≠ 1))
    decide
  | neg A => exact Spec.cPar_default rfl rfl
  | and A B => exact Spec.cPar_default rfl rfl
  | dia A => exact Spec.cPar_default rfl rfl
  | quote k A => exact Spec.cPar_default rfl rfl

theorem sat_revenge_revengeSpec (p : α) : Sat (revengeSpec α).model (revenge (atom p)) := by
  intro x
  rw [ev_iff, ev_imp]
  show (x ≠ 2) ↔ (x ≠ 1 → x = 0)
  revert x
  decide

/-- **The restricted paradoxicality rules are consistent with the revenge sentence.** The
book says only that, with the restriction, the sentence "does not appear to generate a
paradox" (p. 213). -/
theorem revenge_consistent : ¬ (Set.range fun p : α => revenge (atom p)) ⊢[bmlTrPar] .bot := by
  refine not_deriv_bot_of_model (revengeSpec α).model
    (admissible_bmlTrPar cTr_revengeSpec cPar_revengeSpec) ?_
  rintro _ ⟨p, rfl⟩
  exact sat_revenge_revengeSpec p

/-- With the restriction in place, `+Par⌜p⌝` is not derivable for the revenge sentence
(p. 214). -/
theorem revenge_par_not_derivable (p : α) :
    ¬ ({revenge (atom p)} : Set (SFormula α)) ⊢[bmlTrPar] ⊹Par⌜atom p⌝ := by
  intro h
  have hbot : ({revenge (atom p)} : Set (SFormula α)) ⊢[bmlTrPar] .bot :=
    revenge_par_absurd rfl rfl (ax rfl) h
  refine not_deriv_bot_of_model (revengeSpec α).model
    (admissible_bmlTrPar cTr_revengeSpec cPar_revengeSpec) ?_ hbot
  rintro ψ rfl
  exact sat_revenge_revengeSpec p

/-! ### Rejectability (§7.7) -/

/-- The premiss for Bacon's Rejecter: `+(a ⊂⊃ ¬StA⌜a⌝)`, with weak rejectability defined as
the negation of strong assertibility. -/
def rejecter (a : Formula α) : SFormula α := ⊹(a ⇔ ∼StA⌜a⌝)

/-- The premiss for a Rejecter stated with a primitive weak rejectability predicate:
`+(r ⊂⊃ WRej⌜r⌝)`. -/
def primRejecter (r : Formula α) : SFormula α := ⊹(r ⇔ WRej⌜r⌝)

section

variable {S : System} {s : Bool} {Γ : Set (SFormula α)} {A a r : Formula α}

/-- Asserting the Rejecter is absurd. Uses (+StAI.). -/
theorem rejecter_absurd (hsta : S.sta.ok s = true) (hR : Deriv S s Γ (rejecter a))
    (h : Deriv S s Γ (⊹a)) : Deriv S s Γ .bot :=
  absurd_pos_posNeg (staI hsta h) (iffMp hR h)

/-- Asserting the negation of the Rejecter is absurd. Uses (+StAE.). -/
theorem rejecter_neg_absurd (hsta : S.sta.ok s = true) (hR : Deriv S s Γ (rejecter a))
    (h : Deriv S s Γ (⊹∼a)) : Deriv S s Γ .bot :=
  absurd_pos_posNeg
    (staE hsta (taut₂ (X' := biff (.atom a) (.neg (.atom StA⌜a⌝))) (Y' := .neg (.atom a))
      (Z' := .atom StA⌜a⌝) rfl rfl rfl hR h (by cpl)))
    h

/-- The rules for a primitive weak rejectability predicate make a Rejecter absurd without
any use of Smileian reductio* (p. 216). -/
theorem primRejecter_absurd (hmc : S.mc.ok s = true) (hR : Deriv S s Γ (primRejecter r)) :
    Deriv S s Γ .bot := by
  have h1 : Deriv S s Γ (⊖r) :=
    sr1 (weakRej (hyp _ _) (mcE hmc (iffMp (hR.weaken_insert _) (hyp _ _))))
  exact weakRej (iffMpr hR (mcI hmc h1)) h1

/-- (⊕WRejI.), p. 217, with `WRej` defined as `¬StA`. -/
theorem wassWRejI (hw : S.wass.ok s = true) (hsta : S.sta.ok s = true)
    (h : Deriv S s Γ (⊖A)) : Deriv S s Γ (⊕∼StA⌜A⌝) :=
  sr4 hw (weakRej (staE hsta (negNegE (hyp _ _))) (h.weaken_insert _))

/-- (⊕WRejE.), p. 217, with `WRej` defined as `¬StA`. -/
theorem wassWRejE (hw : S.wass.ok s = true) (hsta : S.sta.ok s = true)
    (h : Deriv S s Γ (⊕∼StA⌜A⌝)) : Deriv S s Γ (⊖A) :=
  sr1 (weakAss hw (h.weaken_insert _) (negNegI (staI hsta (hyp _ _))))

end

/-- **The Rejecter Paradox** (§7.7, p. 216): with the strong assertibility rules allowed
inside Smileian reductio*, the Rejecter yields absurdity. -/
theorem naive_rejecter_absurd (a : Formula α) :
    ({rejecter a} : Set (SFormula α)) ⊢[bmlTrStANaive] .bot := by
  have hneg : ({rejecter a} : Set (SFormula α)) ⊢[bmlTrStANaive] ⊟a :=
    sr1s (Δ := {rejecter a}) subset_rfl (StrongSet.singleton trivial)
      (rejecter_absurd rfl (ax (Or.inr rfl)) (hyp _ _))
  exact rejecter_neg_absurd rfl (ax rfl) (posNegI hneg)

/-- With the restriction in place the Rejecter is weakly rejected (p. 216). -/
theorem rejecter_wrej (a : Formula α) : ({rejecter a} : Set (SFormula α)) ⊢[bmlTrStA] ⊖a :=
  sr1 (rejecter_absurd rfl (ax (Or.inr rfl)) (hyp _ _))

/-- With the restriction in place the negation of the Rejecter is weakly rejected
(p. 216). -/
theorem rejecter_wrejNeg (a : Formula α) :
    ({rejecter a} : Set (SFormula α)) ⊢[bmlTrStA] ⊖∼a :=
  sr1 (rejecter_neg_absurd rfl (ax (Or.inr rfl)) (hyp _ _))

/-- A model with two points in which every atom is a Rejecter: `StA⌜p⌝` is true exactly
where the atom `p` is false. -/
def rejecterSpec (α : Type u) : Spec Bool α where
  val := fun b _ => b = true
  quote := fun k A =>
    match k, A with
    | .sta, .atom _ => some (fun b => ¬ b = true)
    | _, _ => none

theorem cTr_rejecterSpec : CTr (rejecterSpec α).model := by
  refine Spec.cTr fun A f hq => ?_
  cases A <;> cases hq

theorem cStA_rejecterSpec : CStA (rejecterSpec α).model := by
  refine Spec.cStA fun A f hq => ?_
  cases A with
  | atom p =>
    obtain rfl : (fun b : Bool => ¬ b = true) = f := Option.some.inj hq
    exact ⟨fun h => absurd (h false) (show ¬ (false = true) by decide),
      fun h => absurd rfl (h true)⟩
  | neg A => cases hq
  | and A B => cases hq
  | dia A => cases hq
  | quote k A => cases hq

/-- **The restricted strong assertibility rules are consistent with the Rejecter**
(p. 216, "It is possible to show…"): the Rejecter premisses for all atoms, together with
the weak rejection of an atom and of its negation, do not yield absurdity. -/
theorem rejecter_consistent (q : α) :
    ¬ ((Set.range fun p : α => rejecter (atom p)) ∪ {⊖(atom q), ⊖∼(atom q)}) ⊢[bmlTrStA]
      .bot := by
  refine not_deriv_bot_of_model (rejecterSpec α).model
    (admissible_bmlTrStA cTr_rejecterSpec cStA_rejecterSpec) ?_
  rintro ψ (⟨p, rfl⟩ | rfl | rfl)
  · intro b
    rw [ev_iff]
    show (b = true) ↔ ¬ ¬ (b = true)
    exact not_not.symm
  · exact ⟨false, fun h => by cases h⟩
  · exact ⟨true, fun h => h rfl⟩

/-- **A primitive weak rejectability predicate is inconsistent** (p. 216): adding its
rules to `BMLTr` yields absurdity from a Rejecter even when the rules are kept out of
Smileian reductio*. -/
theorem primRejecter_inconsistent (r : Formula α) :
    ({primRejecter r} : Set (SFormula α)) ⊢[bmlTrWRej] .bot :=
  primRejecter_absurd rfl (ax rfl)

end Multilateral.Truth
