/-
Multilateral logic with a truth predicate: the calculi of Chapter 7 and a way of building
models for them.

Source: *Reasoning with Attitude*, Chapter 7.
-/
import Multilateral.Truth.Soundness

namespace Multilateral.Truth

universe u w

variable {α : Type u} {ι : Type w}

open Formula

/-! ### The calculi of Chapter 7 -/

/-- BML with the truth rules allowed everywhere, as in §7.3. It is inconsistent. -/
def naiveTr : System := { tr := .evidence }

/-- `BMLTr` (§7.4): BML with the truth rules, excluded from Smileian reductio*. -/
def bmlTr : System := { tr := .commit }

/-- `BMLTr` with the paradoxicality rules allowed in starred subderivations (§7.6). -/
def bmlTrParNaive : System := { tr := .commit, par := .evidence }

/-- `BMLTr` with the paradoxicality rules excluded from starred subderivations (§7.6). -/
def bmlTrPar : System := { tr := .commit, par := .commit }

/-- `BMLTr` with the strong assertibility rules allowed in starred subderivations
(§7.7). -/
def bmlTrStANaive : System := { tr := .commit, sta := .evidence }

/-- `BMLTr` with the strong assertibility rules excluded from starred subderivations
(§7.7). -/
def bmlTrStA : System := { tr := .commit, sta := .commit }

/-- `BMLTr` with the rules for a primitive weak rejectability predicate, excluded from
starred subderivations (§7.7). -/
def bmlTrWRej : System := { tr := .commit, mc := .commit }

/-- EML with the truth rules, excluded from Smileian reductio* (§7.8). -/
def emlTr : System :=
  { wass := .evidence, posDiaI := .evidence, wassDiaI := .evidence, diaE := .commit,
    tr := .commit }

/-- EML with the truth rules but without (+◇I.). -/
def emlTrNoPosDiaI : System :=
  { wass := .evidence, wassDiaI := .evidence, diaE := .commit, tr := .commit }

/-! ### Building models

A `Spec` gives the valuation of the atoms at each point and lists the opaque sentences
that get a special interpretation. Everything not listed gets the transparent one: `Tr⌜A⌝`
and `StA⌜A⌝` are true where `A` is, `◇A` is true if `A` is true somewhere, `Par⌜A⌝` is
false, and `WRej⌜A⌝` is true if `A` is false somewhere. -/

/-- A recipe for a model. -/
structure Spec (ι : Type w) (α : Type u) : Type (max u w) where
  /-- The atoms true at each point. -/
  val : ι → α → Prop
  /-- Special interpretations of sentences `◇A`. -/
  dia : Formula α → Option (ι → Prop) := fun _ => none
  /-- Special interpretations of sentences `k⌜A⌝`. -/
  quote : Pred → Formula α → Option (ι → Prop) := fun _ _ => none

namespace Spec

variable (σ : Spec ι α)

/-- Truth at a point of the model described by a recipe. -/
def ev : Formula α → ι → Prop
  | .atom p, x => σ.val x p
  | .neg A, x => ¬ ev A x
  | .and A B, x => ev A x ∧ ev B x
  | .dia A, x => (σ.dia A).getD (fun _ => ∃ y, ev A y) x
  | .quote k A, x =>
    (σ.quote k A).getD
      (fun x =>
        match k with
        | .tr => ev A x
        | .sta => ev A x
        | .par => False
        | .wrej => ∃ y, ¬ ev A y) x

/-- The model described by a recipe. -/
def model : ι → Point α :=
  fun x => ⟨σ.val x, fun A => σ.ev (.dia A) x, fun k A => σ.ev (.quote k A) x⟩

theorem ev_model (A : Formula α) (x : ι) : A.ev (σ.model x) ↔ σ.ev A x := by
  induction A with
  | atom p => exact Iff.rfl
  | neg A ih => exact not_congr ih
  | and A B ihA ihB => exact and_congr ihA ihB
  | dia A _ => exact Iff.rfl
  | quote k A _ => exact Iff.rfl

variable {σ}

theorem ev_dia_some {A : Formula α} {f : ι → Prop} (h : σ.dia A = some f) (x : ι) :
    σ.ev (◇A) x ↔ f x := by
  simp [ev, h]

theorem ev_dia_none {A : Formula α} (h : σ.dia A = none) (x : ι) :
    σ.ev (◇A) x ↔ ∃ y, σ.ev A y := by
  simp [ev, h]

theorem ev_quote_some {k : Pred} {A : Formula α} {f : ι → Prop} (h : σ.quote k A = some f)
    (x : ι) : σ.ev (.quote k A) x ↔ f x := by
  simp [ev, h]

theorem ev_tr_none {A : Formula α} (h : σ.quote .tr A = none) (x : ι) :
    σ.ev (Tr⌜A⌝) x ↔ σ.ev A x := by
  simp [ev, h]

theorem ev_sta_none {A : Formula α} (h : σ.quote .sta A = none) (x : ι) :
    σ.ev (StA⌜A⌝) x ↔ σ.ev A x := by
  simp [ev, h]

theorem ev_par_none {A : Formula α} (h : σ.quote .par A = none) (x : ι) :
    ¬ σ.ev (Par⌜A⌝) x := by
  simp [ev, h]

/-- The truth condition holds if it holds for the sentences with a special
interpretation. -/
theorem cTr
    (h : ∀ A f, σ.quote .tr A = some f →
      ((∀ x, σ.ev A x) ↔ ∀ x, f x) ∧ ((∀ x, ¬ σ.ev A x) ↔ ∀ x, ¬ f x)) :
    CTr σ.model := by
  intro A
  have e : ∀ x, A.ev (σ.model x) ↔ σ.ev A x := σ.ev_model A
  cases hq : σ.quote .tr A with
  | none =>
    have t : ∀ x, (σ.model x).quote .tr A ↔ σ.ev A x := fun x => ev_tr_none hq x
    exact ⟨by simp only [e, t], by simp only [e, t]⟩
  | some f =>
    have t : ∀ x, (σ.model x).quote .tr A ↔ f x := fun x => ev_quote_some hq x
    obtain ⟨h1, h2⟩ := h A f hq
    exact ⟨by simpa only [e, t] using h1, by simpa only [e, t] using h2⟩

/-- The strong assertibility condition holds if it holds for the sentences with a special
interpretation. -/
theorem cStA (h : ∀ A f, σ.quote .sta A = some f → ((∀ x, σ.ev A x) ↔ ∀ x, f x)) :
    CStA σ.model := by
  intro A
  have e : ∀ x, A.ev (σ.model x) ↔ σ.ev A x := σ.ev_model A
  cases hq : σ.quote .sta A with
  | none =>
    have t : ∀ x, (σ.model x).quote .sta A ↔ σ.ev A x := fun x => ev_sta_none hq x
    simp only [e, t]
  | some f =>
    have t : ∀ x, (σ.model x).quote .sta A ↔ f x := fun x => ev_quote_some hq x
    simpa only [e, t] using h A f hq

/-- The paradoxicality condition at a sentence whose truth and paradoxicality get the
transparent interpretation. -/
theorem cPar_default [Nonempty ι] {A : Formula α} (ht : σ.quote .tr A = none)
    (hp : σ.quote .par A = none) :
    ((∀ x, ¬ (A.ev (σ.model x) ↔ (σ.model x).quote .tr A)) →
        ∀ x, (σ.model x).quote .par A) ∧
      ¬ ((∀ x, (σ.model x).quote .par A) ∧
        ∀ x, (A.ev (σ.model x) ↔ (σ.model x).quote .tr A)) := by
  have agree : ∀ x, (A.ev (σ.model x) ↔ (σ.model x).quote .tr A) :=
    fun x => (σ.ev_model A x).trans (ev_tr_none ht x).symm
  exact ⟨fun h => absurd (agree (Classical.arbitrary ι)) (h _),
    fun h => ev_par_none hp (Classical.arbitrary ι) (h.1 _)⟩

/-- The condition for the `◇`-eliminations holds if it holds for the sentences with a
special interpretation. -/
theorem cDiaE (h : ∀ A f, σ.dia A = some f → (∃ x, f x) → ∃ x, σ.ev A x) :
    CDiaE σ.model := by
  intro A
  have e : ∀ x, A.ev (σ.model x) ↔ σ.ev A x := σ.ev_model A
  cases hq : σ.dia A with
  | none =>
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (ev_dia_none hq x).1 hx
    exact ⟨y, (e y).2 hy⟩
  | some f =>
    rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := h A f hq ⟨x, (ev_dia_some hq x).1 hx⟩
    exact ⟨y, (e y).2 hy⟩

/-- The condition for (⊕◇I.) holds at each point taken alone if it holds there for the
sentences with a special interpretation. -/
theorem cWassDiaI_point (h : ∀ A f, σ.dia A = some f → ∀ x, σ.ev A x → f x) (x : ι) :
    CWassDiaI (fun _ : PUnit.{w + 1} => σ.model x) := by
  rintro A ⟨_, hx⟩
  refine ⟨PUnit.unit, ?_⟩
  have hx' : σ.ev A x := (σ.ev_model A x).1 hx
  cases hq : σ.dia A with
  | none => exact (ev_dia_none hq x).2 ⟨x, hx'⟩
  | some f => exact (ev_dia_some hq x).2 (h A f hq x hx')

/-- The condition for (⊕◇I.) holds if it holds point by point. -/
theorem cWassDiaI (h : ∀ A f, σ.dia A = some f → ∀ x, σ.ev A x → f x) :
    CWassDiaI σ.model := by
  rintro A ⟨x, hx⟩
  obtain ⟨_, h'⟩ := cWassDiaI_point h x A ⟨PUnit.unit, hx⟩
  exact ⟨x, h'⟩

end Spec

/-! ### Admissibility for the calculi of Chapter 7 -/

section Admissible

variable {M : ι → Point α}

/-- A condition that a calculus does not impose. -/
local macro "vac" : term => `(fun h' => absurd h' (by decide))

theorem admissible_bmlTr (h : CTr M) : Admissible M bmlTr :=
  ⟨⟨vac, vac, vac, fun _ => h, vac, vac, vac⟩, fun _ => ⟨vac, vac, vac, vac, vac, vac, vac⟩⟩

theorem admissible_bmlTrPar (h : CTr M) (hp : CPar M) : Admissible M bmlTrPar :=
  ⟨⟨vac, vac, vac, fun _ => h, fun _ => hp, vac, vac⟩,
    fun _ => ⟨vac, vac, vac, vac, vac, vac, vac⟩⟩

theorem admissible_bmlTrStA (h : CTr M) (hs : CStA M) : Admissible M bmlTrStA :=
  ⟨⟨vac, vac, vac, fun _ => h, vac, fun _ => hs, vac⟩,
    fun _ => ⟨vac, vac, vac, vac, vac, vac, vac⟩⟩

theorem admissible_emlTrNoPosDiaI (h : CTr M) (hd : CDiaE M) (hw : CWassDiaI M)
    (hwp : ∀ x, CWassDiaI (fun _ : PUnit.{w + 1} => M x)) : Admissible M emlTrNoPosDiaI :=
  ⟨⟨vac, fun _ => hw, fun _ => hd, fun _ => h, vac, vac, vac⟩,
    fun x => ⟨vac, fun _ => hwp x, vac, vac, vac, vac, vac⟩⟩

end Admissible

end Multilateral.Truth
