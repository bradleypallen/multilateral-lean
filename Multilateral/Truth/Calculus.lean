/-
Multilateral logic with a truth predicate: a family of natural deduction calculi.

Source: *Reasoning with Attitude*, Chapter 7.

The chapter moves between many calculi: BML with the truth rules, with or without the
restriction that keeps them out of Smileian reductio*; the same with paradoxicality or
assertibility rules added; and EML with the truth rules. They differ only in which groups
of rules are present and whether a group may be used inside a starred subderivation. A
`System` records that choice, and one inductive definition covers all of them.
-/
import Multilateral.Truth.Syntax

namespace Multilateral.Truth

universe u

variable {α : Type u}

open Formula

/-- The status of a group of rules in a calculus. -/
inductive Level : Type
  /-- The rules are absent. -/
  | off
  /-- The rules are present but excluded from starred subderivations: in the book's terms
  they preserve commitment but not evidence. -/
  | commit
  /-- The rules are present and may be used in starred subderivations. -/
  | evidence
  deriving DecidableEq

/-- Whether rules at a given level may be used; the flag says whether we are inside a
starred subderivation. -/
def Level.ok : Level → Bool → Bool
  | .off, _ => false
  | .commit, starred => !starred
  | .evidence, _ => true

/-- A calculus: the status of each optional group of rules. The coordination principles
for `+`, `−` and `⊖` and the rules for `¬` and `∧` are always present. -/
structure System : Type where
  /-- The coordination principles for weak assertion: (Weak Assertion), (SR₃), (SR₄). -/
  wass : Level := .off
  /-- (+◇I.) -/
  posDiaI : Level := .off
  /-- (⊕◇I.) -/
  wassDiaI : Level := .off
  /-- The `◇`-eliminations (+◇E.) and (⊕◇E.). -/
  diaE : Level := .off
  /-- The truth rules (+TrI.), (+TrE.), (−TrI.), (−TrE.). -/
  tr : Level := .off
  /-- The paradoxicality rules (+ParI.), (+ParE.). -/
  par : Level := .off
  /-- The strong assertibility rules (+StAI.), (+StAE.). -/
  sta : Level := .off
  /-- The rules (+WRejI.), (+WRejE.) for a primitive weak rejectability predicate. -/
  mc : Level := .off

/-- Derivability. `Deriv S starred Γ c` says that `c` is derivable from premisses in `Γ`
in the calculus `S`; when `starred` is true only rules allowed inside starred
subderivations are used. -/
inductive Deriv (S : System) : Bool → Set (SFormula α) → Concl α → Prop
  /-- A premiss may be used. -/
  | ax {s : Bool} {Γ : Set (SFormula α)} {φ : SFormula α} : φ ∈ Γ → Deriv S s Γ φ
  /-- (Strong Rejection) -/
  | strongRej {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv S s Γ (⊹A) → Deriv S s Γ (⊟A) → Deriv S s Γ .bot
  /-- (SR₁*) -/
  | sr1s {s : Bool} {Γ Δ : Set (SFormula α)} {A : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv S true (insert (⊹A) Δ) .bot → Deriv S s Γ (⊟A)
  /-- (SR₂*) -/
  | sr2s {s : Bool} {Γ Δ : Set (SFormula α)} {A : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv S true (insert (⊟A) Δ) .bot → Deriv S s Γ (⊹A)
  /-- (Weak Rejection) -/
  | weakRej {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv S s Γ (⊹A) → Deriv S s Γ (⊖A) → Deriv S s Γ .bot
  /-- (SR₁) -/
  | sr1 {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv S s (insert (⊹A) Γ) .bot → Deriv S s Γ (⊖A)
  /-- (SR₂) -/
  | sr2 {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv S s (insert (⊖A) Γ) .bot → Deriv S s Γ (⊹A)
  /-- (Weak Assertion) -/
  | weakAss {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.wass.ok s = true) :
      Deriv S s Γ (⊕A) → Deriv S s Γ (⊟A) → Deriv S s Γ .bot
  /-- (SR₃) -/
  | sr3 {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.wass.ok s = true) :
      Deriv S s (insert (⊕A) Γ) .bot → Deriv S s Γ (⊟A)
  /-- (SR₄) -/
  | sr4 {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.wass.ok s = true) :
      Deriv S s (insert (⊟A) Γ) .bot → Deriv S s Γ (⊕A)
  /-- (−¬I.) -/
  | negNegI {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv S s Γ (⊹A) → Deriv S s Γ (⊟∼A)
  /-- (−¬E.) -/
  | negNegE {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv S s Γ (⊟∼A) → Deriv S s Γ (⊹A)
  /-- (+¬I.) -/
  | posNegI {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv S s Γ (⊟A) → Deriv S s Γ (⊹∼A)
  /-- (+¬E.) -/
  | posNegE {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} :
      Deriv S s Γ (⊹∼A) → Deriv S s Γ (⊟A)
  /-- (+∧I.) -/
  | andI {s : Bool} {Γ : Set (SFormula α)} {A B : Formula α} :
      Deriv S s Γ (⊹A) → Deriv S s Γ (⊹B) → Deriv S s Γ (⊹(A ⋏ B))
  /-- (+∧E.₁) -/
  | andE1 {s : Bool} {Γ : Set (SFormula α)} {A B : Formula α} :
      Deriv S s Γ (⊹(A ⋏ B)) → Deriv S s Γ (⊹A)
  /-- (+∧E.₂) -/
  | andE2 {s : Bool} {Γ : Set (SFormula α)} {A B : Formula α} :
      Deriv S s Γ (⊹(A ⋏ B)) → Deriv S s Γ (⊹B)
  /-- (+◇I.) -/
  | posDiaI {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.posDiaI.ok s = true) :
      Deriv S s Γ (⊕A) → Deriv S s Γ (⊹◇A)
  /-- (⊕◇I.) -/
  | wassDiaI {s : Bool} {Γ : Set (SFormula α)} {A : Formula α}
      (h : S.wassDiaI.ok s = true) : Deriv S s Γ (⊕A) → Deriv S s Γ (⊕◇A)
  /-- (+◇E.) -/
  | posDiaE {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.diaE.ok s = true) :
      Deriv S s Γ (⊹◇A) → Deriv S s Γ (⊕A)
  /-- (⊕◇E.) -/
  | wassDiaE {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.diaE.ok s = true) :
      Deriv S s Γ (⊕◇A) → Deriv S s Γ (⊕A)
  /-- (+TrI.) -/
  | posTrI {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.tr.ok s = true) :
      Deriv S s Γ (⊹A) → Deriv S s Γ (⊹Tr⌜A⌝)
  /-- (+TrE.) -/
  | posTrE {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.tr.ok s = true) :
      Deriv S s Γ (⊹Tr⌜A⌝) → Deriv S s Γ (⊹A)
  /-- (−TrI.) -/
  | negTrI {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.tr.ok s = true) :
      Deriv S s Γ (⊟A) → Deriv S s Γ (⊟Tr⌜A⌝)
  /-- (−TrE.) -/
  | negTrE {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.tr.ok s = true) :
      Deriv S s Γ (⊟Tr⌜A⌝) → Deriv S s Γ (⊟A)
  /-- (+ParI.): the subderivation from `+(A ⊂⊃ Tr⌜A⌝)` to absurdity is starred. -/
  | parI {s : Bool} {Γ Δ : Set (SFormula α)} {A : Formula α} (h : S.par.ok s = true) :
      Δ ⊆ Γ → StrongSet Δ → Deriv S true (insert (⊹(A ⇔ Tr⌜A⌝)) Δ) .bot →
      Deriv S s Γ (⊹Par⌜A⌝)
  /-- (+ParE.) -/
  | parE {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.par.ok s = true) :
      Deriv S s Γ (⊹Par⌜A⌝) → Deriv S s Γ (⊹(A ⇔ Tr⌜A⌝)) → Deriv S s Γ .bot
  /-- (+StAI.) -/
  | staI {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.sta.ok s = true) :
      Deriv S s Γ (⊹A) → Deriv S s Γ (⊹StA⌜A⌝)
  /-- (+StAE.) -/
  | staE {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.sta.ok s = true) :
      Deriv S s Γ (⊹StA⌜A⌝) → Deriv S s Γ (⊹A)
  /-- (+WRejI.) for the primitive weak rejectability predicate. -/
  | mcI {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.mc.ok s = true) :
      Deriv S s Γ (⊖A) → Deriv S s Γ (⊹WRej⌜A⌝)
  /-- (+WRejE.) for the primitive weak rejectability predicate. -/
  | mcE {s : Bool} {Γ : Set (SFormula α)} {A : Formula α} (h : S.mc.ok s = true) :
      Deriv S s Γ (⊹WRej⌜A⌝) → Deriv S s Γ (⊖A)

/-- Derivability in the calculus `S`. -/
scoped notation:50 Γ:51 " ⊢[" S "] " c:51 => Deriv S false Γ c

namespace Deriv

variable {S : System} {s : Bool} {Γ Γ' Δ : Set (SFormula α)} {A B : Formula α}
  {φ : SFormula α} {c : Concl α}

/-- Weakening. -/
theorem weaken (h : Deriv S s Γ c) (hΓ : Γ ⊆ Γ') : Deriv S s Γ' c := by
  induction h generalizing Γ' with
  | ax hφ => exact ax (hΓ hφ)
  | strongRej _ _ ih₁ ih₂ => exact strongRej (ih₁ hΓ) (ih₂ hΓ)
  | sr1s hΔ hs h _ => exact sr1s (hΔ.trans hΓ) hs h
  | sr2s hΔ hs h _ => exact sr2s (hΔ.trans hΓ) hs h
  | weakRej _ _ ih₁ ih₂ => exact weakRej (ih₁ hΓ) (ih₂ hΓ)
  | sr1 _ ih => exact sr1 (ih (Set.insert_subset_insert hΓ))
  | sr2 _ ih => exact sr2 (ih (Set.insert_subset_insert hΓ))
  | weakAss h _ _ ih₁ ih₂ => exact weakAss h (ih₁ hΓ) (ih₂ hΓ)
  | sr3 h _ ih => exact sr3 h (ih (Set.insert_subset_insert hΓ))
  | sr4 h _ ih => exact sr4 h (ih (Set.insert_subset_insert hΓ))
  | negNegI _ ih => exact negNegI (ih hΓ)
  | negNegE _ ih => exact negNegE (ih hΓ)
  | posNegI _ ih => exact posNegI (ih hΓ)
  | posNegE _ ih => exact posNegE (ih hΓ)
  | andI _ _ ih₁ ih₂ => exact andI (ih₁ hΓ) (ih₂ hΓ)
  | andE1 _ ih => exact andE1 (ih hΓ)
  | andE2 _ ih => exact andE2 (ih hΓ)
  | posDiaI h _ ih => exact posDiaI h (ih hΓ)
  | wassDiaI h _ ih => exact wassDiaI h (ih hΓ)
  | posDiaE h _ ih => exact posDiaE h (ih hΓ)
  | wassDiaE h _ ih => exact wassDiaE h (ih hΓ)
  | posTrI h _ ih => exact posTrI h (ih hΓ)
  | posTrE h _ ih => exact posTrE h (ih hΓ)
  | negTrI h _ ih => exact negTrI h (ih hΓ)
  | negTrE h _ ih => exact negTrE h (ih hΓ)
  | parI h hΔ hs d _ => exact parI h (hΔ.trans hΓ) hs d
  | parE h _ _ ih₁ ih₂ => exact parE h (ih₁ hΓ) (ih₂ hΓ)
  | staI h _ ih => exact staI h (ih hΓ)
  | staE h _ ih => exact staE h (ih hΓ)
  | mcI h _ ih => exact mcI h (ih hΓ)
  | mcE h _ ih => exact mcE h (ih hΓ)

/-- Weakening by one premiss. -/
theorem weaken_insert (h : Deriv S s Γ c) (φ : SFormula α) : Deriv S s (insert φ Γ) c :=
  h.weaken (Set.subset_insert φ Γ)

/-- The first premiss of a context is derivable. -/
theorem hyp (φ : SFormula α) (Γ : Set (SFormula α)) : Deriv S s (insert φ Γ) φ :=
  ax (Set.mem_insert φ Γ)

/-- Cut into absurdity on an asserted sentence. -/
theorem cut_pos_bot (h₁ : Deriv S s Γ (⊹A)) (h₂ : Deriv S s (insert (⊹A) Γ) .bot) :
    Deriv S s Γ .bot :=
  weakRej h₁ (sr1 h₂)

/-- Cut on an asserted sentence, into an asserted conclusion. -/
theorem cut_pos (h₁ : Deriv S s Γ (⊹A)) (h₂ : Deriv S s (insert (⊹A) Γ) (⊹B)) :
    Deriv S s Γ (⊹B) := by
  refine sr2 (cut_pos_bot (h₁.weaken_insert _) ?_)
  rw [Set.insert_comm]
  exact weakRej (h₂.weaken_insert _) (hyp _ _)

/-- From absurdity, any assertion follows. -/
theorem exFalso_pos (h : Deriv S s Γ .bot) (A : Formula α) : Deriv S s Γ (⊹A) :=
  sr2 (h.weaken_insert _)

/-- Strong rejection implies weak rejection. -/
theorem wrej_of_neg (h : Deriv S s Γ (⊟A)) : Deriv S s Γ (⊖A) :=
  sr1 (strongRej (hyp _ _) (h.weaken_insert _))

/-- Asserting a sentence and its negation is absurd. -/
theorem absurd_pos_posNeg (h₁ : Deriv S s Γ (⊹A)) (h₂ : Deriv S s Γ (⊹∼A)) :
    Deriv S s Γ .bot :=
  strongRej h₁ (posNegE h₂)

end Deriv

end Multilateral.Truth
