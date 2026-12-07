/-
Multilateral logic with a truth predicate: Epistemic Liars.

Source: *Reasoning with Attitude*, §7.8 (pp. 217–220) and Appendix 7.10 (pp. 225–226).
-/
import Multilateral.Truth.Liar

namespace Multilateral.Truth

universe u

variable {α : Type u}

open Formula Deriv

/-- The premiss for the Weak Epistemic Liar: `+(l ⊂⊃ ◇¬Tr⌜l⌝)`. -/
def weakEpistemicLiar (l : Formula α) : SFormula α := ⊹(l ⇔ ◇∼Tr⌜l⌝)

/-- The premiss for the Strong Epistemic Liar: `+(l ⊂⊃ □¬Tr⌜l⌝)`. -/
def strongEpistemicLiar (l : Formula α) : SFormula α := ⊹(l ⇔ □∼Tr⌜l⌝)

section

variable {S : System} {s : Bool} {Γ : Set (SFormula α)} {A : Formula α}

/-- (⊕¬E.) -/
theorem wassNegE (hw : S.wass.ok s = true) (h : Deriv S s Γ (⊕∼A)) : Deriv S s Γ (⊖A) :=
  sr1 (weakAss hw (h.weaken_insert _) (negNegI (hyp _ _)))

/-- (⊖¬E.) -/
theorem wrejNegE (hw : S.wass.ok s = true) (h : Deriv S s Γ (⊖∼A)) : Deriv S s Γ (⊕A) :=
  sr4 hw (weakRej (posNegI (hyp _ _)) (h.weaken_insert _))

/-- (⊖◇E.). Its only modal ingredient is (+◇I.). -/
theorem wrejDiaE (hw : S.wass.ok s = true) (hd : S.posDiaI.ok s = true)
    (h : Deriv S s Γ (⊖◇A)) : Deriv S s Γ (⊟A) :=
  sr3 hw (weakRej (posDiaI hd (hyp _ _)) (h.weaken_insert _))

/-- (⊕□E.): from `⊕□A` infer `+A`. As the book observes (p. 220), the only modal rule
needed is (+◇I.). -/
theorem wassBoxE (hw : S.wass.ok s = true) (hd : S.posDiaI.ok s = true)
    (h : Deriv S s Γ (⊕□A)) : Deriv S s Γ (⊹A) := by
  have h' : Deriv S s Γ (⊕∼◇∼A) := h
  exact negNegE (wrejDiaE hw hd (wassNegE hw h'))

/-- (+□I.): epistemic strengthening. Uses (⊕◇E.). -/
theorem boxI (hw : S.wass.ok s = true) (he : S.diaE.ok s = true) (h : Deriv S s Γ (⊹A)) :
    Deriv S s Γ (⊹□A) := by
  have h' : Deriv S s (insert (⊖∼◇∼A) Γ) (⊖A) :=
    wassNegE hw (wassDiaE he (wrejNegE hw (hyp _ _)))
  have h'' : Deriv S s Γ (⊹∼◇∼A) := sr2 (weakRej (h.weaken_insert _) h')
  exact h''

end

/-- **The Weak Epistemic Liar Paradox** (p. 225): in EML with the truth rules, even with
those rules excluded from Smileian reductio*, the Weak Epistemic Liar yields absurdity. -/
theorem weakEpistemicLiar_absurd (l : Formula α) :
    ({weakEpistemicLiar l} : Set (SFormula α)) ⊢[emlTr] .bot := by
  -- First, `⊖l`.
  have h1 : ({weakEpistemicLiar l} : Set (SFormula α)) ⊢[emlTr] ⊖l := by
    refine sr1 ?_
    have hl : insert (⊹l) {weakEpistemicLiar l} ⊢[emlTr] ⊹l := hyp _ _
    have hE : insert (⊹l) {weakEpistemicLiar l} ⊢[emlTr] weakEpistemicLiar l :=
      ax (Or.inr rfl)
    exact weakRej (posTrI rfl hl) (wassNegE rfl (posDiaE rfl (iffMp hE hl)))
  -- Then `⊕□Tr⌜l⌝`, from which (⊕□E.) gives `+Tr⌜l⌝`.
  have h2 : ({weakEpistemicLiar l} : Set (SFormula α)) ⊢[emlTr] ⊕□Tr⌜l⌝ := by
    have hd : insert (⊟∼◇∼Tr⌜l⌝) {weakEpistemicLiar l} ⊢[emlTr] ⊹◇∼Tr⌜l⌝ :=
      negNegE (hyp _ _)
    have hE : insert (⊟∼◇∼Tr⌜l⌝) {weakEpistemicLiar l} ⊢[emlTr] weakEpistemicLiar l :=
      ax (Or.inr rfl)
    have h' : ({weakEpistemicLiar l} : Set (SFormula α)) ⊢[emlTr] ⊕∼◇∼Tr⌜l⌝ :=
      sr4 rfl (weakRej (iffMpr hE hd) (h1.weaken_insert _))
    exact h'
  exact weakRej (posTrE rfl (wassBoxE rfl rfl h2)) h1

/-- **The Strong Epistemic Liar Paradox** (p. 226): likewise for the Strong Epistemic
Liar. -/
theorem strongEpistemicLiar_absurd (l : Formula α) :
    ({strongEpistemicLiar l} : Set (SFormula α)) ⊢[emlTr] .bot := by
  -- First, `⊕l`.
  have h1 : ({strongEpistemicLiar l} : Set (SFormula α)) ⊢[emlTr] ⊕l := by
    refine sr4 rfl ?_
    have hn : insert (⊟l) {strongEpistemicLiar l} ⊢[emlTr] ⊟l := hyp _ _
    have hE : insert (⊟l) {strongEpistemicLiar l} ⊢[emlTr] strongEpistemicLiar l :=
      ax (Or.inr rfl)
    exact strongRej (iffMpr hE (boxI rfl rfl (posNegI (negTrI rfl hn)))) hn
  -- Then `⊕□¬Tr⌜l⌝`, from which (⊕□E.) gives `+¬Tr⌜l⌝`.
  have h2 : ({strongEpistemicLiar l} : Set (SFormula α)) ⊢[emlTr] ⊕□∼Tr⌜l⌝ := by
    have hb : insert (⊟□∼Tr⌜l⌝) {strongEpistemicLiar l} ⊢[emlTr] ⊹∼□∼Tr⌜l⌝ :=
      posNegI (hyp _ _)
    have hE : insert (⊟□∼Tr⌜l⌝) {strongEpistemicLiar l} ⊢[emlTr] strongEpistemicLiar l :=
      ax (Or.inr rfl)
    exact sr4 rfl (weakAss rfl (h1.weaken_insert _) (posNegE (iffNotMpr hE hb)))
  exact weakAss rfl h1 (negTrE rfl (posNegE (wassBoxE rfl rfl h2)))

/-! ### Without (+◇I.) the Epistemic Liars are consistent

The book locates the fault in (+◇I.), the one modal rule behind (⊕□E.) (pp. 218–220), and
proposes to restrict it where semantic predicates are involved. It does not specify the
restricted calculus. What can be stated exactly is that the rule is needed: without it,
each Epistemic Liar is consistent. -/

/-- A model for the Weak Epistemic Liar. Every atom `p` is true at one point and false at
the other; `Tr⌜p⌝` is true where `p` is false, and `◇¬Tr⌜p⌝` is true where `p` is true. -/
def weakELSpec (α : Type u) : Spec Bool α where
  val := fun b _ => b = true
  dia := fun A =>
    match A with
    | .neg (.quote .tr (.atom _)) => some (fun b => b = true)
    | _ => none
  quote := fun k A =>
    match k, A with
    | .tr, .atom _ => some (fun b => ¬ b = true)
    | _, _ => none

/-- A model for the Strong Epistemic Liar: as before, except that `◇¬¬Tr⌜p⌝` is true where
`p` is false. -/
def strongELSpec (α : Type u) : Spec Bool α where
  val := fun b _ => b = true
  dia := fun A =>
    match A with
    | .neg (.neg (.quote .tr (.atom _))) => some (fun b => ¬ b = true)
    | _ => none
  quote := fun k A =>
    match k, A with
    | .tr, .atom _ => some (fun b => ¬ b = true)
    | _, _ => none

private theorem cTr_of_liarLike {σ : Spec Bool α} (hv : ∀ b p, σ.val b p ↔ b = true)
    (hq : ∀ A f, σ.quote .tr A = some f → (∃ p, A = atom p) ∧ f = fun b => ¬ b = true) :
    CTr σ.model := by
  refine Spec.cTr fun A f h => ?_
  obtain ⟨⟨p, rfl⟩, rfl⟩ := hq A f h
  have e : ∀ b, σ.ev (atom p) b ↔ b = true := fun b => hv b p
  constructor
  · exact ⟨fun h => absurd ((e false).1 (h false)) (by decide), fun h => absurd rfl (h true)⟩
  · exact ⟨fun h => absurd ((e true).2 rfl) (h true),
      fun h => absurd (show ¬ (false = true) by decide) (h false)⟩

private theorem weakEL_tr (A : Formula α) (f : Bool → Prop)
    (h : (weakELSpec α).quote .tr A = some f) :
    (∃ p, A = atom p) ∧ f = fun b => ¬ b = true := by
  cases A with
  | atom p => exact ⟨⟨p, rfl⟩, (Option.some.inj h).symm⟩
  | neg A => cases h
  | and A B => cases h
  | dia A => cases h
  | quote k A => cases h

private theorem strongEL_tr (A : Formula α) (f : Bool → Prop)
    (h : (strongELSpec α).quote .tr A = some f) :
    (∃ p, A = atom p) ∧ f = fun b => ¬ b = true := by
  cases A with
  | atom p => exact ⟨⟨p, rfl⟩, (Option.some.inj h).symm⟩
  | neg A => cases h
  | and A B => cases h
  | dia A => cases h
  | quote k A => cases h

private theorem weakEL_dia (A : Formula α) (f : Bool → Prop)
    (h : (weakELSpec α).dia A = some f) :
    ∃ p, A = ∼Tr⌜atom p⌝ ∧ f = fun b => b = true := by
  unfold weakELSpec at h
  simp only at h
  split at h
  · exact ⟨_, rfl, (Option.some.inj h).symm⟩
  · cases h

private theorem strongEL_dia (A : Formula α) (f : Bool → Prop)
    (h : (strongELSpec α).dia A = some f) :
    ∃ p, A = ∼∼Tr⌜atom p⌝ ∧ f = fun b => ¬ b = true := by
  unfold strongELSpec at h
  simp only at h
  split at h
  · exact ⟨_, rfl, (Option.some.inj h).symm⟩
  · cases h

private theorem weakEL_ev (p : α) (b : Bool) :
    (weakELSpec α).ev (∼Tr⌜atom p⌝) b ↔ b = true :=
  show ¬ ¬ (b = true) ↔ b = true from not_not

private theorem strongEL_ev (p : α) (b : Bool) :
    (strongELSpec α).ev (∼∼Tr⌜atom p⌝) b ↔ ¬ b = true :=
  show ¬ ¬ ¬ (b = true) ↔ ¬ b = true from not_not

theorem admissible_weakELSpec : Admissible (weakELSpec α).model emlTrNoPosDiaI := by
  have hpt : ∀ A f, (weakELSpec α).dia A = some f → ∀ x, (weakELSpec α).ev A x → f x := by
    intro A f h x hx
    obtain ⟨p, rfl, rfl⟩ := weakEL_dia A f h
    exact (weakEL_ev p x).1 hx
  refine admissible_emlTrNoPosDiaI (cTr_of_liarLike (fun _ _ => Iff.rfl) weakEL_tr)
    (Spec.cDiaE fun A f h _ => ?_) (Spec.cWassDiaI hpt) (Spec.cWassDiaI_point hpt)
  obtain ⟨p, rfl, rfl⟩ := weakEL_dia A f h
  exact ⟨true, (weakEL_ev p true).2 rfl⟩

theorem admissible_strongELSpec : Admissible (strongELSpec α).model emlTrNoPosDiaI := by
  have hpt : ∀ A f, (strongELSpec α).dia A = some f →
      ∀ x, (strongELSpec α).ev A x → f x := by
    intro A f h x hx
    obtain ⟨p, rfl, rfl⟩ := strongEL_dia A f h
    exact (strongEL_ev p x).1 hx
  refine admissible_emlTrNoPosDiaI (cTr_of_liarLike (fun _ _ => Iff.rfl) strongEL_tr)
    (Spec.cDiaE fun A f h _ => ?_) (Spec.cWassDiaI hpt) (Spec.cWassDiaI_point hpt)
  obtain ⟨p, rfl, rfl⟩ := strongEL_dia A f h
  exact ⟨false, (strongEL_ev p false).2 (by decide)⟩

/-- Without (+◇I.), EML with the truth rules is consistent with the Weak Epistemic
Liar. -/
theorem weakEpistemicLiar_consistent :
    ¬ (Set.range fun p : α => weakEpistemicLiar (atom p)) ⊢[emlTrNoPosDiaI] .bot := by
  refine not_deriv_bot_of_model (weakELSpec α).model admissible_weakELSpec ?_
  rintro _ ⟨p, rfl⟩
  intro b
  rw [ev_iff]
  show (b = true) ↔ (b = true)
  exact Iff.rfl

/-- Without (+◇I.), EML with the truth rules is consistent with the Strong Epistemic
Liar. -/
theorem strongEpistemicLiar_consistent :
    ¬ (Set.range fun p : α => strongEpistemicLiar (atom p)) ⊢[emlTrNoPosDiaI] .bot := by
  refine not_deriv_bot_of_model (strongELSpec α).model admissible_strongELSpec ?_
  rintro _ ⟨p, rfl⟩
  intro b
  rw [ev_iff]
  show (b = true) ↔ ¬ ¬ (b = true)
  exact not_not.symm

end Multilateral.Truth
