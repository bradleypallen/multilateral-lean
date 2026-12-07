/-
Moral vocabulary (Chapter 5): the calculus, its models, soundness and completeness.

Source: L. Incurvati and J. J. Schlöder, *Reasoning with Attitude* (OUP 2023), §5.3,
pp. 150–156.

EML is extended by two primitive attitude expressions on acts, disapproval `☹a` ("Lying?
Boo!") and approval `☺a` ("Giving to charity? Hurrah!"), and two predicates of acts,
`wrong` and `right`. The rules are (+WI.), (+WE.) (p. 150), (+RI.), (+RE.) (p. 154) and
(AD-Inconsistency) (p. 155).

The calculus is the instance of `Multilateral.Expressive` for these five rules. See that
module for the one choice the book leaves open: the five rules may be used in starred
subderivations, and `☹a` and `☺a` may be premisses of them.
-/
import Multilateral.Expressive.Completeness

namespace Multilateral.Moral

open Multilateral.EML
open Multilateral.EML.Formula
open Multilateral.Expressive

universe u w

/-- The atomic sentences: descriptive atoms `α`, and `wrong(a)` and `right(a)` for acts `a`
of type `β`. -/
inductive Atom (α β : Type u) : Type u
  /-- A descriptive atom. -/
  | desc : α → Atom α β
  /-- `wrong(a)`. -/
  | wrong : β → Atom α β
  /-- `right(a)`. -/
  | right : β → Atom α β

/-- The primitive attitude expressions on acts. -/
inductive Expr (β : Type u) : Type u
  /-- Disapproval `☹a`: "a? Boo!" -/
  | dis : β → Expr β
  /-- Approval `☺a`: "a? Hurrah!" -/
  | app : β → Expr β

variable {α β : Type u}

/-- The sentence `wrong(a)`. -/
def wrong (a : β) : Formula (Atom α β) := .atom (.wrong a)

/-- The sentence `right(a)`. -/
def right (a : β) : Formula (Atom α β) := .atom (.right a)

/-- The items of the calculus. -/
abbrev MItem (α β : Type u) : Type u := Item (Atom α β) (Expr β)

/-- The expression of disapproval `☹a` as an item. -/
def boo (a : β) : MItem α β := .ex (.dis a)

/-- The expression of approval `☺a` as an item. -/
def hurrah (a : β) : MItem α β := .ex (.app a)

/-- The rules for moral vocabulary. -/
inductive Rule : Lit (Atom α β) (Expr β) → Lit (Atom α β) (Expr β) →
    Option (Lit (Atom α β) (Expr β)) → Prop
  /-- (+WI.): from `☹a` infer `+wrong(a)`. -/
  | wI (a : β) : Rule (.ex (.dis a)) (.ex (.dis a)) (some (.pos (wrong a)))
  /-- (+WE.): from `+wrong(a)` infer `☹a`. -/
  | wE (a : β) : Rule (.pos (wrong a)) (.pos (wrong a)) (some (.ex (.dis a)))
  /-- (+RI.): from `☺a` infer `+right(a)`. -/
  | rI (a : β) : Rule (.ex (.app a)) (.ex (.app a)) (some (.pos (right a)))
  /-- (+RE.): from `+right(a)` infer `☺a`. -/
  | rE (a : β) : Rule (.pos (right a)) (.pos (right a)) (some (.ex (.app a)))
  /-- (AD-Inconsistency): from `☺a` and `☹a` infer `⊥`. -/
  | ad (a : β) : Rule (.ex (.app a)) (.ex (.dis a)) none

/-- The theory of moral vocabulary. -/
def theory : Theory (Atom α β) (Expr β) := ⟨Rule⟩

/-- Derivability of an item with the rules for moral vocabulary, in a given mode. -/
abbrev MDeriv (m : Mode) (Γ : Set (MItem α β)) (φ : MItem α β) : Prop :=
  Deriv theory m Γ (.item φ)

/-- Derivability of absurdity with the rules for moral vocabulary, in a given mode. -/
abbrev MAbsurd (m : Mode) (Γ : Set (MItem α β)) : Prop :=
  Deriv theory m Γ .bot

/-- Derivability in EML with the rules for moral vocabulary. -/
scoped notation:50 Γ:51 " ⊢ᵐ " φ:51 => MDeriv Mode.full Γ φ
/-- Absurdity is derivable in EML with the rules for moral vocabulary. -/
scoped notation:50 Γ:51 " ⊢ᵐ⊥" => MAbsurd Mode.full Γ

section Rules

variable {m : Mode} {Γ : Set (MItem α β)} {a : β}

/-- (+WI.), p. 150. -/
theorem wrongI (h : MDeriv m Γ (boo a)) : MDeriv m Γ ⌜⊹wrong a⌝ := by
  exact Deriv.thy (T := theory) (Rule.wI a) h h

/-- (+WE.), p. 150. -/
theorem wrongE (h : MDeriv m Γ ⌜⊹wrong a⌝) : MDeriv m Γ (boo a) := by
  exact Deriv.thy (T := theory) (Rule.wE a) h h

/-- (+RI.), p. 154. -/
theorem rightI (h : MDeriv m Γ (hurrah a)) : MDeriv m Γ ⌜⊹right a⌝ := by
  exact Deriv.thy (T := theory) (Rule.rI a) h h

/-- (+RE.), p. 154. -/
theorem rightE (h : MDeriv m Γ ⌜⊹right a⌝) : MDeriv m Γ (hurrah a) := by
  exact Deriv.thy (T := theory) (Rule.rE a) h h

/-- (AD-Inconsistency), p. 155. -/
theorem adInconsistency (h₁ : MDeriv m Γ (hurrah a)) (h₂ : MDeriv m Γ (boo a)) : MAbsurd m Γ := by
  exact Deriv.thy (T := theory) (Rule.ad a) h₁ h₂

end Rules

/-- Every attitude expression of the theory has a counterpart: `wrong(a)` for `☹a` and
`right(a)` for `☺a`. -/
def counterparts : Counterparts (theory (α := α) (β := β)) where
  cp
    | .dis a => wrong a
    | .app a => right a
  intro
    | .dis a => Rule.wI a
    | .app a => Rule.rI a
  elim
    | .dis a => Rule.wE a
    | .app a => Rule.rE a

/-! ### Models

The book gives no model theory for moral vocabulary. A *moral model* is a universal model
of EML, over the atoms including `wrong(a)` and `right(a)`, in which no act is both wrong
and right at a point. Disapproval of `a` is satisfied if `wrong(a)` is true at every point,
approval if `right(a)` is. -/

/-- No act is both wrong and right at any point. -/
def Admissible {ι : Type w} (V : ι → Valuation (Atom α β)) : Prop :=
  ∀ x a, ¬ (V x (.wrong a) ∧ V x (.right a))

/-- The attitude expressions in force at a point: `☹a` where `a` is wrong, `☺a` where `a`
is right. -/
def attitude {ι : Type w} (V : ι → Valuation (Atom α β)) : ι → Expr β → Prop
  | x, .dis a => V x (.wrong a)
  | x, .app a => V x (.right a)

/-- Satisfaction in a moral model. -/
def MSat {ι : Type w} (V : ι → Valuation (Atom α β)) (c : Concl (Atom α β) (Expr β)) : Prop :=
  Sat V (attitude V) c

theorem respects_of_admissible {ι : Type w} {V : ι → Valuation (Atom α β)}
    (hV : Admissible V) : Respects theory V (attitude V) := by
  intro p q r hr x hp hq
  cases hr with
  | wI a => exact hp
  | wE a => exact hp
  | rI a => exact hp
  | rE a => exact hp
  | ad a => exact hV x a ⟨hq, hp⟩

/-- In any model of the theory, the attitude expressions in force are fixed by which acts
are wrong and which are right, and no act is both. -/
theorem attitude_of_respects {ι : Type w} {V : ι → Valuation (Atom α β)}
    {X : ι → Expr β → Prop} (hT : Respects theory V X) :
    (∀ x e, X x e ↔ attitude V x e) ∧ Admissible V := by
  have hX : ∀ x e, X x e ↔ attitude V x e := by
    rintro x (a | a)
    · exact ⟨fun h => hT _ _ _ (Rule.wI a) x h h, fun h => hT _ _ _ (Rule.wE a) x h h⟩
    · exact ⟨fun h => hT _ _ _ (Rule.rI a) x h h, fun h => hT _ _ _ (Rule.rE a) x h h⟩
  refine ⟨hX, fun x a h => ?_⟩
  exact hT _ _ _ (Rule.ad a) x ((hX x (.app a)).2 h.2) ((hX x (.dis a)).2 h.1)

private theorem sat_congr {ι : Type w} {V : ι → Valuation (Atom α β)}
    {X X' : ι → Expr β → Prop} (h : ∀ x e, X x e ↔ X' x e) (c : Concl (Atom α β) (Expr β)) :
    Sat V X c ↔ Sat V X' c := by
  rcases c with _ | ⟨φ | e⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · exact forall_congr' fun x => h x e

variable {Γ : Set (MItem α β)} {c : Concl (Atom α β) (Expr β)}

/-- **Soundness**: what is derivable from `Γ` is satisfied by every moral model of `Γ`. -/
theorem soundness (h : Deriv theory .full Γ c) {ι : Type w} [Nonempty ι] (V : ι → Valuation (Atom α β))
    (hV : Admissible V) (hΓ : ∀ ψ ∈ Γ, MSat V (.item ψ)) : MSat V c :=
  Expressive.soundness h V (attitude V) (respects_of_admissible hV) hΓ

/-- **Completeness**: what is satisfied by every moral model of `Γ` is derivable from `Γ`. -/
theorem completeness
    (h : ∀ (ι : Type u) (_ : Nonempty ι) (V : ι → Valuation (Atom α β)), Admissible V →
      (∀ ψ ∈ Γ, MSat V (.item ψ)) → MSat V c) : Deriv theory .full Γ c := by
  refine counterparts.completeness fun ι hne V X hT hΓ => ?_
  obtain ⟨hX, hV⟩ := attitude_of_respects hT
  exact (sat_congr hX c).2 (h ι hne V hV fun ψ hψ => (sat_congr hX _).1 (hΓ ψ hψ))

/-- EML with the rules for moral vocabulary is sound and complete for moral models: it is
the logic of universal models in which nothing is both wrong and right, with disapproval of
an act read as the strong assertion that it is wrong. -/
theorem deriv_iff :
    Deriv theory .full Γ c ↔ ∀ (ι : Type u) (_ : Nonempty ι) (V : ι → Valuation (Atom α β)), Admissible V →
      (∀ ψ ∈ Γ, MSat V (.item ψ)) → MSat V c :=
  ⟨fun h ι hne V hV hΓ => by have := hne; exact soundness h V hV hΓ, completeness⟩

/-- A set of items with a moral model is consistent. -/
theorem consistent_of_model {ι : Type w} [Nonempty ι] (V : ι → Valuation (Atom α β))
    (hV : Admissible V) (hΓ : ∀ ψ ∈ Γ, MSat V (.item ψ)) : Consistent theory Γ :=
  fun h => soundness h V hV hΓ

end Multilateral.Moral
