/-
Attitudes (Chapter 6): expressing, ascribing and having attitudes.

Source: L. Incurvati and J. J. Schlöder, *Reasoning with Attitude* (OUP 2023), Chapter 6,
with the moral vocabulary of Chapter 5.

Chapter 6 displays no rules. It describes them in prose, and this file is a reconstruction:

* §6.2: hope, desire, fear and regret can be expressed directly ("Hopefully", "If only",
  "Oh no", "Regretfully, yes"), and are coordinated with the other speech acts. Two strict
  principles are given: "it is inconsistent to express fear and hope towards the same
  sentence", and "one cannot express regret without being committed to expressing belief
  towards the same sentence" (p. 178). A third, from the assertion of a conditional and
  desire for its consequent to desire for its antecedent, holds "all things being equal"
  (p. 178). The book's defeasible rules are not formalized; the third principle is included
  only in a *strict* variant of the theory, to show what it would give if read strictly.
* §6.3: an attitude ascription is introduced "when someone is observed to express" the
  attitude, and eliminated by drawing "the same conclusions about them as if one had
  observed them" (p. 180). The observation is rendered as an item `observed s x`, which is
  not a sentence, and the elimination rule as the passage from the ascription back to it.
* §6.4: *S has the attitude of belief towards A* is interderivable with *S believes that A*
  under strong assertion and under strong rejection (p. 185).

The calculus is an instance of `Multilateral.Expressive`. See that module for the choice
that the rules may be used in starred subderivations.
-/
import Multilateral.Expressive.Completeness

namespace Multilateral.Attitudes

open Multilateral.EML
open Multilateral.EML.Formula
open Multilateral.Expressive

universe u w

/-- The further attitudes of §6.2 that can be expressed directly towards a sentence. -/
inductive Kind : Type
  | hope
  | fear
  | desire
  | regret

/-- An attitude expression with its content: one of the four speech acts of EML towards a
sentence (`+` expresses belief, `−` disbelief, `⊖` refraining from believing, `⊕` refraining
from disbelieving), hope, fear, desire or regret towards a sentence, or disapproval or
approval of an act. `F` is the type of sentences and `β` the type of acts. -/
inductive Expr (F β : Type u) : Type u
  /-- A speech act of EML towards a sentence. -/
  | force : Sign → F → Expr F β
  /-- Hope, fear, desire or regret towards a sentence. -/
  | att : Kind → F → Expr F β
  /-- Disapproval of an act. -/
  | dis : β → Expr F β
  /-- Approval of an act. -/
  | app : β → Expr F β

/-- The atomic sentences, for descriptive atoms `α`, acts `β` and agents `σ`. Attitude
ascriptions are atomic: the sentence under the attitude verb is not open to the logic. -/
inductive Atom (α β σ : Type u) : Type u
  /-- A descriptive atom. -/
  | desc : α → Atom α β σ
  /-- `wrong(a)`. -/
  | wrong : β → Atom α β σ
  /-- `right(a)`. -/
  | right : β → Atom α β σ
  /-- An attitude ascription: *S believes that A*, *S hopes that A*, *S disapproves of a*. -/
  | asc : σ → Expr (Formula (Atom α β σ)) β → Atom α β σ
  /-- *S has the attitude of belief towards A*, and likewise for the other attitudes. -/
  | has : σ → Expr (Formula (Atom α β σ)) β → Atom α β σ

/-- The sentences. -/
abbrev Sentence (α β σ : Type u) : Type u := Formula (Atom α β σ)

/-- The primitive attitude expressions and observations: these are not sentences. -/
inductive Prim (α β σ : Type u) : Type u
  /-- The speaker's expression of hope, fear, desire or regret towards a sentence. -/
  | own : Kind → Sentence α β σ → Prim α β σ
  /-- The speaker's expression of disapproval of an act. -/
  | dis : β → Prim α β σ
  /-- The speaker's expression of approval of an act. -/
  | app : β → Prim α β σ
  /-- The agent has been observed to express the attitude, sincerely. -/
  | obs : σ → Expr (Sentence α β σ) β → Prim α β σ

variable {α β σ : Type u}

/-- The items of the calculus. -/
abbrev AItem (α β σ : Type u) : Type u := Item (Atom α β σ) (Prim α β σ)

/-! ### Vocabulary -/

/-- `wrong(a)`. -/
def wrong (a : β) : Sentence α β σ := .atom (.wrong a)

/-- `right(a)`. -/
def right (a : β) : Sentence α β σ := .atom (.right a)

/-- The attitude ascription *S x-es*. -/
def ascribes (s : σ) (x : Expr (Sentence α β σ) β) : Sentence α β σ := .atom (.asc s x)

/-- *S has the attitude x*. -/
def hasAttitude (s : σ) (x : Expr (Sentence α β σ) β) : Sentence α β σ := .atom (.has s x)

/-- *S believes that A*. -/
def believes (s : σ) (A : Sentence α β σ) : Sentence α β σ := ascribes s (.force .pos A)

/-- *S hopes that A*. -/
def hopes (s : σ) (A : Sentence α β σ) : Sentence α β σ := ascribes s (.att .hope A)

/-- *S disapproves of a*. -/
def disapproves (s : σ) (a : β) : Sentence α β σ := ascribes s (.dis a)

/-- The speaker's expression of disapproval, "a? Boo!" -/
def boo (a : β) : AItem α β σ := .ex (.dis a)

/-- The speaker's expression of approval, "a? Hurrah!" -/
def hurrah (a : β) : AItem α β σ := .ex (.app a)

/-- The speaker's expression of hope, fear, desire or regret towards `A`. -/
def own (k : Kind) (A : Sentence α β σ) : AItem α β σ := .ex (.own k A)

/-- The observation that `s` has sincerely expressed the attitude `x`. -/
def observed (s : σ) (x : Expr (Sentence α β σ) β) : AItem α β σ := .ex (.obs s x)

/-! ### The rules -/

/-- The rules. `Rule false` is the theory used throughout; `Rule true` adds the principle
for desire read strictly. -/
inductive Rule : Bool → Lit (Atom α β σ) (Prim α β σ) → Lit (Atom α β σ) (Prim α β σ) →
    Option (Lit (Atom α β σ) (Prim α β σ)) → Prop
  /-- (+WI.), p. 150. -/
  | wI {b : Bool} (a : β) : Rule b (.ex (.dis a)) (.ex (.dis a)) (some (.pos (wrong a)))
  /-- (+WE.), p. 150. -/
  | wE {b : Bool} (a : β) : Rule b (.pos (wrong a)) (.pos (wrong a)) (some (.ex (.dis a)))
  /-- (+RI.), p. 154. -/
  | rI {b : Bool} (a : β) : Rule b (.ex (.app a)) (.ex (.app a)) (some (.pos (right a)))
  /-- (+RE.), p. 154. -/
  | rE {b : Bool} (a : β) : Rule b (.pos (right a)) (.pos (right a)) (some (.ex (.app a)))
  /-- (AD-Inconsistency), p. 155. -/
  | ad {b : Bool} (a : β) : Rule b (.ex (.app a)) (.ex (.dis a)) none
  /-- It is inconsistent to express hope and fear towards the same sentence (p. 178). -/
  | hopeFear {b : Bool} (A : Sentence α β σ) :
      Rule b (.ex (.own .hope A)) (.ex (.own .fear A)) none
  /-- Expressing regret commits one to expressing belief towards the same sentence
  (p. 178). -/
  | regret {b : Bool} (A : Sentence α β σ) :
      Rule b (.ex (.own .regret A)) (.ex (.own .regret A)) (some (.pos A))
  /-- Introduction of an attitude ascription: from the observation that `s` has expressed
  the attitude, sincerely (p. 180). -/
  | ascI {b : Bool} (s : σ) (x : Expr (Sentence α β σ) β) :
      Rule b (.ex (.obs s x)) (.ex (.obs s x)) (some (.pos (ascribes s x)))
  /-- Elimination of an attitude ascription: one may conclude what one could from the
  observation (p. 180). -/
  | ascE {b : Bool} (s : σ) (x : Expr (Sentence α β σ) β) :
      Rule b (.pos (ascribes s x)) (.pos (ascribes s x)) (some (.ex (.obs s x)))
  /-- From *S x-es* to *S has the attitude x* (p. 185). -/
  | hasI {b : Bool} (s : σ) (x : Expr (Sentence α β σ) β) :
      Rule b (.pos (ascribes s x)) (.pos (ascribes s x)) (some (.pos (hasAttitude s x)))
  /-- From *S has the attitude x* to *S x-es* (p. 185). -/
  | hasE {b : Bool} (s : σ) (x : Expr (Sentence α β σ) β) :
      Rule b (.pos (hasAttitude s x)) (.pos (hasAttitude s x)) (some (.pos (ascribes s x)))
  /-- The principle for desire, read strictly and with the material conditional: from the
  assertion of `A ⊃ B` and desire towards `B`, desire towards `A`. The book states it
  "all things being equal" (p. 178). -/
  | desire (A B : Sentence α β σ) :
      Rule true (.pos (A ⇒ B)) (.ex (.own .desire B)) (some (.ex (.own .desire A)))

/-- The theory of attitudes; with `strict = true`, including the strict principle for
desire. -/
def theory (strict : Bool) : Theory (Atom α β σ) (Prim α β σ) := ⟨Rule strict⟩

/-- Derivability of an item. -/
abbrev ADeriv (strict : Bool) (m : Mode) (Γ : Set (AItem α β σ)) (φ : AItem α β σ) : Prop :=
  Deriv (theory strict) m Γ (.item φ)

/-- Derivability of absurdity. -/
abbrev AAbsurd (strict : Bool) (m : Mode) (Γ : Set (AItem α β σ)) : Prop :=
  Deriv (theory strict) m Γ .bot

/-- Derivability in EML with the rules for attitudes. -/
scoped notation:50 Γ:51 " ⊢ᵃ " φ:51 => ADeriv false Mode.full Γ φ
/-- Absurdity is derivable in EML with the rules for attitudes. -/
scoped notation:50 Γ:51 " ⊢ᵃ⊥" => AAbsurd false Mode.full Γ

section Rules

variable {b : Bool} {m : Mode} {Γ : Set (AItem α β σ)} {a : β} {s : σ}
  {x : Expr (Sentence α β σ) β} {A : Sentence α β σ}

/-- (+WI.) -/
theorem wrongI (h : ADeriv b m Γ (boo a)) : ADeriv b m Γ ⌜⊹wrong a⌝ := by
  exact Deriv.thy (T := theory b) (Rule.wI a) h h

/-- (+WE.) -/
theorem wrongE (h : ADeriv b m Γ ⌜⊹wrong a⌝) : ADeriv b m Γ (boo a) := by
  exact Deriv.thy (T := theory b) (Rule.wE a) h h

/-- Hope and fear towards the same sentence are jointly absurd (p. 178). -/
theorem hopeFear (h₁ : ADeriv b m Γ (own .hope A)) (h₂ : ADeriv b m Γ (own .fear A)) :
    AAbsurd b m Γ := by
  exact Deriv.thy (T := theory b) (Rule.hopeFear A) h₁ h₂

/-- Regret commits one to belief (p. 178). -/
theorem belief_of_regret (h : ADeriv b m Γ (own .regret A)) : ADeriv b m Γ ⌜⊹A⌝ := by
  exact Deriv.thy (T := theory b) (Rule.regret A) h h

/-- Introduction of an attitude ascription (p. 180). -/
theorem ascI (h : ADeriv b m Γ (observed s x)) : ADeriv b m Γ ⌜⊹ascribes s x⌝ := by
  exact Deriv.thy (T := theory b) (Rule.ascI s x) h h

/-- Elimination of an attitude ascription (p. 180). -/
theorem ascE (h : ADeriv b m Γ ⌜⊹ascribes s x⌝) : ADeriv b m Γ (observed s x) := by
  exact Deriv.thy (T := theory b) (Rule.ascE s x) h h

/-- From the ascription to having the attitude, under strong assertion (p. 185). -/
theorem hasI (h : ADeriv b m Γ ⌜⊹ascribes s x⌝) : ADeriv b m Γ ⌜⊹hasAttitude s x⌝ := by
  exact Deriv.thy (T := theory b) (Rule.hasI s x) h h

/-- From having the attitude to the ascription, under strong assertion (p. 185). -/
theorem hasE (h : ADeriv b m Γ ⌜⊹hasAttitude s x⌝) : ADeriv b m Γ ⌜⊹ascribes s x⌝ := by
  exact Deriv.thy (T := theory b) (Rule.hasE s x) h h

end Rules

/-! ### Models

The book gives no model theory for attitude ascriptions. In the models used here an
ascription is an atom, true or false at each point; *S has the attitude* is true where the
ascription is; and the speaker's own expressions of hope, fear, desire and regret are in
force or not in the model as a whole, as given by `O`. -/

/-- The conditions on a model. -/
structure Admissible {ι : Type w} (V : ι → Valuation (Atom α β σ))
    (O : Kind → Sentence α β σ → Prop) : Prop where
  /-- No act is both wrong and right at a point. -/
  moral : ∀ x a, ¬ (V x (.wrong a) ∧ V x (.right a))
  /-- An agent has an attitude just where the attitude is ascribed. -/
  has : ∀ x s e, V x (.has s e) ↔ V x (.asc s e)
  /-- Hope and fear towards the same sentence are not both in force. -/
  hopeFear : ∀ A, ¬ (O .hope A ∧ O .fear A)
  /-- What is regretted is true at every point. -/
  regret : ∀ A, O .regret A → ∀ x, A.uEval V x

/-- The attitude expressions and observations in force at a point. -/
def attitude {ι : Type w} (V : ι → Valuation (Atom α β σ)) (O : Kind → Sentence α β σ → Prop) :
    ι → Prim α β σ → Prop
  | _, .own k A => O k A
  | x, .dis a => V x (.wrong a)
  | x, .app a => V x (.right a)
  | x, .obs s e => V x (.asc s e)

/-- Satisfaction in a model. -/
def ASat {ι : Type w} (V : ι → Valuation (Atom α β σ)) (O : Kind → Sentence α β σ → Prop)
    (c : Concl (Atom α β σ) (Prim α β σ)) : Prop :=
  Sat V (attitude V O) c

theorem respects_of_admissible {ι : Type w} {V : ι → Valuation (Atom α β σ)}
    {O : Kind → Sentence α β σ → Prop} (hV : Admissible V O) :
    Respects (theory false) V (attitude V O) := by
  intro p q r hr x hp hq
  cases hr with
  | wI a => exact hp
  | wE a => exact hp
  | rI a => exact hp
  | rE a => exact hp
  | ad a => exact hV.moral x a ⟨hq, hp⟩
  | hopeFear A => exact hV.hopeFear A ⟨hp, hq⟩
  | regret A => exact hV.regret A hp x
  | ascI s e => exact hp
  | ascE s e => exact hp
  | hasI s e => exact (hV.has x s e).2 hp
  | hasE s e => exact (hV.has x s e).1 hp

variable {Γ : Set (AItem α β σ)} {c : Concl (Atom α β σ) (Prim α β σ)}

/-- **Soundness**: what is derivable from `Γ` is satisfied by every model of `Γ`. -/
theorem soundness (h : Deriv (theory false) .full Γ c) {ι : Type w} [Nonempty ι]
    (V : ι → Valuation (Atom α β σ)) (O : Kind → Sentence α β σ → Prop)
    (hV : Admissible V O) (hΓ : ∀ ψ ∈ Γ, ASat V O (.item ψ)) : ASat V O c :=
  Expressive.soundness h V (attitude V O) (respects_of_admissible hV) hΓ

/-- A set of items with a model is consistent. -/
theorem consistent_of_model {ι : Type w} [Nonempty ι] (V : ι → Valuation (Atom α β σ))
    (O : Kind → Sentence α β σ → Prop) (hV : Admissible V O)
    (hΓ : ∀ ψ ∈ Γ, ASat V O (.item ψ)) : Consistent (theory false) Γ :=
  fun h => soundness h V O hV hΓ

end Multilateral.Attitudes
