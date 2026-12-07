/-
Multilateral logic with a truth predicate: model theory and soundness.

Source: *Reasoning with Attitude*, §7.4 (p. 205) and §7.5. The book says that the
consistency of the theory of truth "can be shown by providing a model", extending the
model theory of Chapter 3, and refers elsewhere for it. This file supplies such a model
theory for every calculus of the family and proves soundness.

A model has points, as in Chapters 3 and 4. At each point the atoms are evaluated
classically, and so are the sentences `Tr⌜A⌝`, `◇A` and the like, which a point treats as
opaque. The rules that give these expressions their meaning correspond to conditions on
the model as a whole: the truth rules say that `A` is true at every point just in case
`Tr⌜A⌝` is, and false at every point just in case `Tr⌜A⌝` is. This is the supervaluational
picture of §7.5. A starred subderivation is interpreted at a single point, where those
global conditions say nothing; that is why rules excluded from starred subderivations
need not be transparent point by point.
-/
import Multilateral.Truth.Calculus

namespace Multilateral.Truth

universe u w

variable {α : Type u}

open Formula

/-- A point of a model: a valuation of the atoms and of the opaque sentences. -/
structure Point (α : Type u) : Type u where
  /-- The atoms true at this point. -/
  val : α → Prop
  /-- Whether `◇A` counts as true at this point. -/
  dia : Formula α → Prop
  /-- Whether the predicate `k` counts as true of `A` at this point. -/
  quote : Pred → Formula α → Prop

namespace Formula

/-- Truth of a sentence at a point. -/
def ev (pt : Point α) : Formula α → Prop
  | atom p => pt.val p
  | neg A => ¬ ev pt A
  | and A B => ev pt A ∧ ev pt B
  | dia A => pt.dia A
  | quote k A => pt.quote k A

@[simp] theorem ev_neg (pt : Point α) (A : Formula α) : (∼A).ev pt ↔ ¬ A.ev pt := Iff.rfl

@[simp] theorem ev_and (pt : Point α) (A B : Formula α) :
    (A ⋏ B).ev pt ↔ A.ev pt ∧ B.ev pt := Iff.rfl

@[simp] theorem ev_imp (pt : Point α) (A B : Formula α) :
    (A ⇒ B).ev pt ↔ (A.ev pt → B.ev pt) := by
  simp only [Formula.imp, ev_neg, ev_and]
  tauto

@[simp] theorem ev_iff (pt : Point α) (A B : Formula α) :
    (A ⇔ B).ev pt ↔ (A.ev pt ↔ B.ev pt) := by
  simp only [Formula.iff, ev_and, ev_imp]
  tauto

@[simp] theorem ev_or (pt : Point α) (A B : Formula α) :
    (A ⋎ B).ev pt ↔ A.ev pt ∨ B.ev pt := by
  simp only [Formula.or, ev_neg, ev_and]
  tauto

end Formula

/-- Satisfaction of a signed sentence in a model, read globally as in BML and EML. -/
def Sat {ι : Type w} (M : ι → Point α) : Concl α → Prop
  | .bot => False
  | .sf ⟨.pos, A⟩ => ∀ x, A.ev (M x)
  | .sf ⟨.neg, A⟩ => ∀ x, ¬ A.ev (M x)
  | .sf ⟨.wrej, A⟩ => ∃ x, ¬ A.ev (M x)
  | .sf ⟨.wass, A⟩ => ∃ x, A.ev (M x)

/-! ### The condition each group of rules imposes on a model -/

section Conditions

variable {ι : Type w} (M : ι → Point α)

/-- (+◇I.): what is true somewhere is possible everywhere. -/
def CPosDiaI : Prop := ∀ A, (∃ x, A.ev (M x)) → ∀ x, (M x).dia A

/-- (⊕◇I.): what is true somewhere is possible somewhere. -/
def CWassDiaI : Prop := ∀ A, (∃ x, A.ev (M x)) → ∃ x, (M x).dia A

/-- (+◇E.) and (⊕◇E.): what is possible somewhere is true somewhere. -/
def CDiaE : Prop := ∀ A, (∃ x, (M x).dia A) → ∃ x, A.ev (M x)

/-- The truth rules: `A` and `Tr⌜A⌝` are true everywhere together, and false everywhere
together. -/
def CTr : Prop :=
  ∀ A, ((∀ x, A.ev (M x)) ↔ ∀ x, (M x).quote .tr A) ∧
    ((∀ x, ¬ A.ev (M x)) ↔ ∀ x, ¬ (M x).quote .tr A)

/-- The paradoxicality rules: if `A` and `Tr⌜A⌝` differ at every point then `Par⌜A⌝` is true
everywhere; and `Par⌜A⌝` is not true everywhere while `A` and `Tr⌜A⌝` agree everywhere. -/
def CPar : Prop :=
  ∀ A, ((∀ x, ¬ (A.ev (M x) ↔ (M x).quote .tr A)) → ∀ x, (M x).quote .par A) ∧
    ¬ ((∀ x, (M x).quote .par A) ∧ ∀ x, (A.ev (M x) ↔ (M x).quote .tr A))

/-- The strong assertibility rules: `A` and `StA⌜A⌝` are true everywhere together. -/
def CStA : Prop := ∀ A, (∀ x, A.ev (M x)) ↔ ∀ x, (M x).quote .sta A

/-- The rules for a primitive weak rejectability predicate: `A` is false somewhere just
in case `WRej⌜A⌝` is true everywhere. -/
def CMc : Prop := ∀ A, (∃ x, ¬ A.ev (M x)) ↔ ∀ x, (M x).quote .wrej A

/-- The conditions a model must meet for the rules of `S` usable at a given place:
outside starred subderivations (`starred = false`) or inside them. -/
structure Holds (S : System) (starred : Bool) : Prop where
  posDiaI : S.posDiaI.ok starred = true → CPosDiaI M
  wassDiaI : S.wassDiaI.ok starred = true → CWassDiaI M
  diaE : S.diaE.ok starred = true → CDiaE M
  tr : S.tr.ok starred = true → CTr M
  par : S.par.ok starred = true → CPar M
  sta : S.sta.ok starred = true → CStA M
  mc : S.mc.ok starred = true → CMc M

/-- A model is admissible for `S` if it meets the conditions of all the rules of `S`, and
each of its points, taken alone, meets the conditions of the rules that `S` allows inside
starred subderivations. -/
def Admissible (S : System) : Prop :=
  Holds M S false ∧ ∀ x, Holds (fun _ : PUnit.{w + 1} => M x) S true

end Conditions

section

variable {ι : Type w} {M : ι → Point α}

private theorem models_insert {Γ : Set (SFormula α)} {φ : SFormula α}
    (hΓ : ∀ ψ ∈ Γ, Sat M ψ) (hφ : Sat M φ) : ∀ ψ ∈ insert φ Γ, Sat M ψ := by
  rintro ψ (rfl | hψ)
  · exact hφ
  · exact hΓ ψ hψ

/-- Strong sentences persist when a model is collapsed onto one of its points. -/
theorem Sat.collapse {φ : SFormula α} (hs : φ.Strong) (h : Sat M φ) (x : ι) :
    Sat (fun _ : PUnit.{w + 1} => M x) φ := by
  obtain ⟨sg, A⟩ := φ
  cases sg with
  | pos => exact fun _ => h x
  | neg => exact fun _ => h x
  | wrej => exact absurd hs (SFormula.not_strong_wrej A)
  | wass => exact absurd hs (SFormula.not_strong_wass A)

end

/-- The main lemma: a derivation is sound for every model that meets the conditions of
the rules it may use, provided each point of the model meets the conditions of the rules
allowed in starred subderivations. -/
theorem sound_aux {S : System} {s : Bool} {Γ : Set (SFormula α)} {c : Concl α}
    (h : Deriv S s Γ c) :
    ∀ (ι : Type w) [Nonempty ι] (M : ι → Point α), Holds M S s →
      (∀ x, Holds (fun _ : PUnit.{w + 1} => M x) S true) → (∀ ψ ∈ Γ, Sat M ψ) →
      Sat M c := by
  induction h with
  | ax hφ => exact fun ι _ M _ _ hΓ => hΓ _ hφ
  | strongRej _ _ ih₁ ih₂ =>
    intro ι _ M hH hP hΓ
    exact ih₂ ι M hH hP hΓ (Classical.arbitrary ι) (ih₁ ι M hH hP hΓ _)
  | sr1s hΔ hs _ ih =>
    intro ι _ M _ hP hΓ x hx
    exact ih PUnit (fun _ => M x) (hP x) (fun _ => hP x)
      (models_insert (fun ψ hψ => (hΓ ψ (hΔ hψ)).collapse (hs ψ hψ) x) (fun _ => hx))
  | sr2s hΔ hs _ ih =>
    intro ι _ M _ hP hΓ x
    by_contra hx
    exact ih PUnit (fun _ => M x) (hP x) (fun _ => hP x)
      (models_insert (fun ψ hψ => (hΓ ψ (hΔ hψ)).collapse (hs ψ hψ) x) (fun _ => hx))
  | weakRej _ _ ih₁ ih₂ =>
    intro ι _ M hH hP hΓ
    obtain ⟨x, hx⟩ := ih₂ ι M hH hP hΓ
    exact hx (ih₁ ι M hH hP hΓ x)
  | sr1 _ ih =>
    intro ι _ M hH hP hΓ
    by_contra hc
    refine ih ι M hH hP (models_insert hΓ ?_)
    intro x
    by_contra hx
    exact hc ⟨x, hx⟩
  | sr2 _ ih =>
    intro ι _ M hH hP hΓ x
    by_contra hx
    exact ih ι M hH hP (models_insert hΓ ⟨x, hx⟩)
  | weakAss _ _ _ ih₁ ih₂ =>
    intro ι _ M hH hP hΓ
    obtain ⟨x, hx⟩ := ih₁ ι M hH hP hΓ
    exact ih₂ ι M hH hP hΓ x hx
  | sr3 _ _ ih =>
    intro ι _ M hH hP hΓ x hx
    exact ih ι M hH hP (models_insert hΓ ⟨x, hx⟩)
  | sr4 _ _ ih =>
    intro ι _ M hH hP hΓ
    by_contra hc
    refine ih ι M hH hP (models_insert hΓ ?_)
    intro x hx
    exact hc ⟨x, hx⟩
  | negNegI _ ih => exact fun ι _ M hH hP hΓ x hx => hx (ih ι M hH hP hΓ x)
  | negNegE _ ih =>
    intro ι _ M hH hP hΓ x
    by_contra hx
    exact ih ι M hH hP hΓ x hx
  | posNegI _ ih => exact fun ι _ M hH hP hΓ => ih ι M hH hP hΓ
  | posNegE _ ih => exact fun ι _ M hH hP hΓ => ih ι M hH hP hΓ
  | andI _ _ ih₁ ih₂ =>
    exact fun ι _ M hH hP hΓ x => ⟨ih₁ ι M hH hP hΓ x, ih₂ ι M hH hP hΓ x⟩
  | andE1 _ ih => exact fun ι _ M hH hP hΓ x => (ih ι M hH hP hΓ x).1
  | andE2 _ ih => exact fun ι _ M hH hP hΓ x => (ih ι M hH hP hΓ x).2
  | posDiaI h _ ih => exact fun ι _ M hH hP hΓ => hH.posDiaI h _ (ih ι M hH hP hΓ)
  | wassDiaI h _ ih => exact fun ι _ M hH hP hΓ => hH.wassDiaI h _ (ih ι M hH hP hΓ)
  | posDiaE h _ ih =>
    exact fun ι _ M hH hP hΓ =>
      hH.diaE h _ ⟨Classical.arbitrary ι, ih ι M hH hP hΓ _⟩
  | wassDiaE h _ ih => exact fun ι _ M hH hP hΓ => hH.diaE h _ (ih ι M hH hP hΓ)
  | posTrI h _ ih => exact fun ι _ M hH hP hΓ => ((hH.tr h) _).1.1 (ih ι M hH hP hΓ)
  | posTrE h _ ih => exact fun ι _ M hH hP hΓ => ((hH.tr h) _).1.2 (ih ι M hH hP hΓ)
  | negTrI h _ ih => exact fun ι _ M hH hP hΓ => ((hH.tr h) _).2.1 (ih ι M hH hP hΓ)
  | negTrE h _ ih => exact fun ι _ M hH hP hΓ => ((hH.tr h) _).2.2 (ih ι M hH hP hΓ)
  | parI h hΔ hs _ ih =>
    -- At each point, `A` and `Tr⌜A⌝` must differ: otherwise that point alone would be a
    -- model of the assumption `+(A ⊂⊃ Tr⌜A⌝)` and of the strong premisses.
    intro ι _ M hH hP hΓ
    refine ((hH.par h) _).1 fun y hy => ?_
    exact ih PUnit (fun _ => M y) (hP y) (fun _ => hP y)
      (models_insert (fun ψ hψ => (hΓ ψ (hΔ hψ)).collapse (hs ψ hψ) y)
        (fun _ => (ev_iff _ _ _).2 hy))
  | parE h _ _ ih₁ ih₂ =>
    exact fun ι _ M hH hP hΓ =>
      ((hH.par h) _).2 ⟨ih₁ ι M hH hP hΓ, fun x => (ev_iff _ _ _).1 (ih₂ ι M hH hP hΓ x)⟩
  | staI h _ ih => exact fun ι _ M hH hP hΓ => ((hH.sta h) _).1 (ih ι M hH hP hΓ)
  | staE h _ ih => exact fun ι _ M hH hP hΓ => ((hH.sta h) _).2 (ih ι M hH hP hΓ)
  | mcI h _ ih => exact fun ι _ M hH hP hΓ => ((hH.mc h) _).1 (ih ι M hH hP hΓ)
  | mcE h _ ih => exact fun ι _ M hH hP hΓ => ((hH.mc h) _).2 (ih ι M hH hP hΓ)

/-- **Soundness**: what is derivable in `S` holds in every admissible model of the
premisses. -/
theorem soundness {S : System} {Γ : Set (SFormula α)} {c : Concl α} (h : Γ ⊢[S] c)
    {ι : Type w} [Nonempty ι] (M : ι → Point α) (hM : Admissible M S)
    (hΓ : ∀ ψ ∈ Γ, Sat M ψ) : Sat M c :=
  sound_aux h ι M hM.1 hM.2 hΓ

/-- A set of signed sentences with an admissible model is consistent. -/
theorem not_deriv_bot_of_model {S : System} {Γ : Set (SFormula α)} {ι : Type w}
    [Nonempty ι] (M : ι → Point α) (hM : Admissible M S) (hΓ : ∀ ψ ∈ Γ, Sat M ψ) :
    ¬ Γ ⊢[S] .bot :=
  fun h => soundness h M hM hΓ

end Multilateral.Truth
