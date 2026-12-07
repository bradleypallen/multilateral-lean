/-
EML with further attitude expressions: models and soundness.

The book gives no model theory for Chapters 5 and 6. The one used here extends the universal
models of EML: every point decides, besides the atoms, which primitive attitude expressions
are in force, and the rules of the theory hold at every point. A primitive attitude
expression is satisfied by a model if it is in force at every point, as a strong assertion
is satisfied if its sentence is true at every point.

Soundness is proved by translation into EML over a language with one fresh atom for each
primitive attitude expression, where the rules of the theory become premisses.
-/
import Multilateral.Expressive.Calculus

namespace Multilateral.Expressive

open Multilateral.EML
open Multilateral.EML.Formula

universe u w

variable {α ε : Type u}

/-! ### Models -/

/-- Truth of a literal at a point: `V` is the valuation of the atoms and `X` says which
primitive attitude expressions are in force. -/
def Lit.Holds {ι : Type w} (V : ι → Valuation α) (X : ι → ε → Prop) : Lit α ε → ι → Prop
  | .ex e, x => X x e
  | .pos A, x => A.uEval V x

/-- Truth of the conclusion of a rule at a point. -/
def Lit.HoldsConcl {ι : Type w} (V : ι → Valuation α) (X : ι → ε → Prop) :
    Option (Lit α ε) → ι → Prop
  | none, _ => False
  | some l, x => l.Holds V X x

/-- `V` and `X` form a model of the theory `T` if every rule of `T` preserves truth at
every point. -/
def Respects (T : Theory α ε) {ι : Type w} (V : ι → Valuation α) (X : ι → ε → Prop) : Prop :=
  ∀ p q r, T.rule p q r → ∀ x, p.Holds V X x → q.Holds V X x → Lit.HoldsConcl V X r x

/-- Satisfaction in a model: signed sentences as in EML; a primitive attitude expression is
satisfied if it is in force at every point. -/
def Sat {ι : Type w} (V : ι → Valuation α) (X : ι → ε → Prop) : Concl α ε → Prop
  | .bot => False
  | .item (.sf φ) => USat V (EML.Concl.sf φ)
  | .item (.ex e) => ∀ x, X x e

/-! ### Translation into EML -/

/-- A sentence, in the language with a fresh atom for each primitive attitude expression. -/
def lift : Formula α → Formula (α ⊕ ε)
  | .atom p => .atom (.inl p)
  | .neg A => .neg (lift A)
  | .and A B => .and (lift A) (lift B)
  | .dia A => .dia (lift A)

/-- The valuation of the extended language determined by `V` and `X`. -/
def joint {ι : Type w} (V : ι → Valuation α) (X : ι → ε → Prop) : ι → Valuation (α ⊕ ε) :=
  fun x => Sum.elim (V x) (X x)

theorem uEval_lift {ι : Type w} (V : ι → Valuation α) (X : ι → ε → Prop) (A : Formula α)
    (x : ι) : (lift A : Formula (α ⊕ ε)).uEval (joint V X) x ↔ A.uEval V x := by
  induction A generalizing x with
  | atom p => exact Iff.rfl
  | neg A ih => exact not_congr (ih x)
  | and A B ihA ihB => exact and_congr (ihA x) (ihB x)
  | dia A ih => exact exists_congr fun y => ih y

/-- The sentence of the extended language for a literal. -/
def Lit.tr : Lit α ε → Formula (α ⊕ ε)
  | .ex e => .atom (.inr e)
  | .pos A => lift A

/-- The signed sentence of the extended language for an item: a primitive attitude
expression becomes the strong assertion of its atom. -/
def Item.tr : Item α ε → SFormula (α ⊕ ε)
  | .sf ⟨s, A⟩ => ⟨s, lift A⟩
  | .ex e => ⊹(.atom (.inr e))

/-- Translation of conclusions. -/
def Concl.tr : Concl α ε → EML.Concl (α ⊕ ε)
  | .bot => .bot
  | .item φ => .sf φ.tr

/-- The premiss that stands for a rule: `−(p ∧ q)` for a rule with conclusion `⊥`, and
`+((p ∧ q) ⊃ r)` otherwise. -/
def axiomOf (p q : Lit α ε) : Option (Lit α ε) → SFormula (α ⊕ ε)
  | none => ⊟(p.tr ⋏ q.tr)
  | some r => ⊹((p.tr ⋏ q.tr) ⇒ r.tr)

/-- The premisses that stand for the rules of a theory. -/
def Axioms (T : Theory α ε) : Set (SFormula (α ⊕ ε)) :=
  {φ | ∃ p q r, T.rule p q r ∧ φ = axiomOf p q r}

theorem Lit.tr_item (p : Lit α ε) :
    (Concl.tr (.item p.item) : EML.Concl (α ⊕ ε)) = .sf (⊹p.tr) := by
  cases p <;> rfl

theorem strong_axiomOf (p q : Lit α ε) (r : Option (Lit α ε)) : (axiomOf p q r).Strong := by
  cases r <;> exact trivial

theorem Item.strong_tr {φ : Item α ε} (h : φ.Strong) : φ.tr.Strong := by
  rcases φ with ⟨s, A⟩ | e
  · exact h
  · exact trivial

/-- A derivation in the extended calculus becomes an EML derivation whose premisses include
the premisses that stand for the rules of the theory. -/
theorem Deriv.toEML {T : Theory α ε} {m : Mode} {Γ : Set (Item α ε)} {c : Concl α ε}
    (h : Deriv T m Γ c) :
    ∀ Γ' : Set (SFormula (α ⊕ ε)), (∀ ψ ∈ Γ, ψ.tr ∈ Γ') → Axioms T ⊆ Γ' →
      EML.Deriv m Γ' c.tr := by
  -- The strong subcontext of a starred subderivation, together with the rule premisses.
  have star : ∀ {Δ Γ : Set (Item α ε)} {Γ' : Set (SFormula (α ⊕ ε))}, Δ ⊆ Γ → StrongSet Δ →
      (∀ ψ ∈ Γ, ψ.tr ∈ Γ') → Axioms T ⊆ Γ' →
      Item.tr '' Δ ∪ Axioms T ⊆ Γ' ∧ EML.StrongSet (Item.tr '' Δ ∪ Axioms T) := by
    intro Δ Γ Γ' hΔ hs hΓ hAx
    refine ⟨?_, ?_⟩
    · rintro _ (⟨ψ, hψ, rfl⟩ | hχ)
      · exact hΓ ψ (hΔ hψ)
      · exact hAx hχ
    · rintro _ (⟨ψ, hψ, rfl⟩ | ⟨p, q, r, _, rfl⟩)
      · exact Item.strong_tr (hs ψ hψ)
      · exact strong_axiomOf p q r
  have sub : ∀ {Δ : Set (Item α ε)} (χ : Item α ε),
      (∀ ψ ∈ insert χ Δ, ψ.tr ∈ insert χ.tr (Item.tr '' Δ ∪ Axioms T)) ∧
        Axioms T ⊆ insert χ.tr (Item.tr '' Δ ∪ Axioms T) := by
    intro Δ χ
    refine ⟨?_, fun _ h => Or.inr (Or.inr h)⟩
    rintro ψ (rfl | hψ)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨ψ, hψ, rfl⟩)
  have ins : ∀ {Γ : Set (Item α ε)} {Γ' : Set (SFormula (α ⊕ ε))} (χ : Item α ε),
      (∀ ψ ∈ Γ, ψ.tr ∈ Γ') → ∀ ψ ∈ insert χ Γ, ψ.tr ∈ insert χ.tr Γ' := by
    rintro Γ Γ' χ hΓ ψ (rfl | hψ)
    · exact Or.inl rfl
    · exact Or.inr (hΓ ψ hψ)
  induction h with
  | ax hφ => exact fun Γ' hΓ _ => EML.Deriv.ax (hΓ _ hφ)
  | strongRej _ _ ih₁ ih₂ =>
    exact fun Γ' hΓ hAx => EML.Deriv.strongRej (ih₁ Γ' hΓ hAx) (ih₂ Γ' hΓ hAx)
  | @sr1s _ _ _ A hΔ hs _ ih =>
    intro Γ' hΓ hAx
    obtain ⟨hsub, hstr⟩ := star hΔ hs hΓ hAx
    exact EML.Deriv.sr1s hsub hstr (ih _ (sub (Item.sf (⊹A))).1 (sub (Item.sf (⊹A))).2)
  | @sr2s _ _ _ A hΔ hs _ ih =>
    intro Γ' hΓ hAx
    obtain ⟨hsub, hstr⟩ := star hΔ hs hΓ hAx
    exact EML.Deriv.sr2s hsub hstr (ih _ (sub (Item.sf (⊟A))).1 (sub (Item.sf (⊟A))).2)
  | weakRej _ _ ih₁ ih₂ =>
    exact fun Γ' hΓ hAx => EML.Deriv.weakRej (ih₁ Γ' hΓ hAx) (ih₂ Γ' hΓ hAx)
  | @sr1 _ _ A _ ih =>
    exact fun Γ' hΓ hAx => EML.Deriv.sr1 (ih _ (ins (Item.sf (⊹A)) hΓ)
      (hAx.trans (Set.subset_insert _ _)))
  | @sr2 _ _ A _ ih =>
    exact fun Γ' hΓ hAx => EML.Deriv.sr2 (ih _ (ins (Item.sf (⊖A)) hΓ)
      (hAx.trans (Set.subset_insert _ _)))
  | weakAss _ _ ih₁ ih₂ =>
    exact fun Γ' hΓ hAx => EML.Deriv.weakAss (ih₁ Γ' hΓ hAx) (ih₂ Γ' hΓ hAx)
  | @sr3 _ _ A _ ih =>
    exact fun Γ' hΓ hAx => EML.Deriv.sr3 (ih _ (ins (Item.sf (⊕A)) hΓ)
      (hAx.trans (Set.subset_insert _ _)))
  | @sr4 _ _ A _ ih =>
    exact fun Γ' hΓ hAx => EML.Deriv.sr4 (ih _ (ins (Item.sf (⊟A)) hΓ)
      (hAx.trans (Set.subset_insert _ _)))
  | posDiaI _ ih => exact fun Γ' hΓ hAx => EML.Deriv.posDiaI (ih Γ' hΓ hAx)
  | posDiaE _ ih => exact fun Γ' hΓ hAx => EML.Deriv.posDiaE (ih Γ' hΓ hAx)
  | wassDiaI _ ih => exact fun Γ' hΓ hAx => EML.Deriv.wassDiaI (ih Γ' hΓ hAx)
  | wassDiaE _ ih => exact fun Γ' hΓ hAx => EML.Deriv.wassDiaE (ih Γ' hΓ hAx)
  | negNegI _ ih => exact fun Γ' hΓ hAx => EML.Deriv.negNegI (ih Γ' hΓ hAx)
  | negNegE _ ih => exact fun Γ' hΓ hAx => EML.Deriv.negNegE (ih Γ' hΓ hAx)
  | posNegI _ ih => exact fun Γ' hΓ hAx => EML.Deriv.posNegI (ih Γ' hΓ hAx)
  | posNegE _ ih => exact fun Γ' hΓ hAx => EML.Deriv.posNegE (ih Γ' hΓ hAx)
  | andI _ _ ih₁ ih₂ =>
    exact fun Γ' hΓ hAx => EML.Deriv.andI (ih₁ Γ' hΓ hAx) (ih₂ Γ' hΓ hAx)
  | andE1 _ ih => exact fun Γ' hΓ hAx => EML.Deriv.andE1 (ih Γ' hΓ hAx)
  | andE2 _ ih => exact fun Γ' hΓ hAx => EML.Deriv.andE2 (ih Γ' hΓ hAx)
  | @thy m _ p q r hr _ _ ih₁ ih₂ =>
    intro Γ' hΓ hAx
    have h₁ : EML.Deriv m Γ' (EML.Concl.sf (⊹p.tr)) := p.tr_item ▸ ih₁ Γ' hΓ hAx
    have h₂ : EML.Deriv m Γ' (EML.Concl.sf (⊹q.tr)) := q.tr_item ▸ ih₂ Γ' hΓ hAx
    have hax : EML.Deriv m Γ' (EML.Concl.sf (axiomOf p q r)) :=
      EML.Deriv.ax (hAx ⟨p, q, r, hr, rfl⟩)
    cases r with
    | none => exact EML.Deriv.strongRej (EML.Deriv.andI h₁ h₂) hax
    | some r =>
      have h₃ : EML.Deriv m Γ' (EML.Concl.sf (⊹r.tr)) :=
        EML.Deriv.impE hax (EML.Deriv.andI h₁ h₂)
      exact r.tr_item ▸ h₃

/-! ### Soundness -/

theorem Lit.holds_tr {ι : Type w} (V : ι → Valuation α) (X : ι → ε → Prop) (p : Lit α ε)
    (x : ι) : p.tr.uEval (joint V X) x ↔ p.Holds V X x := by
  cases p with
  | ex e => exact Iff.rfl
  | pos A => exact uEval_lift V X A x

theorem usat_tr {ι : Type w} (V : ι → Valuation α) (X : ι → ε → Prop) (c : Concl α ε) :
    USat (joint V X) c.tr ↔ Sat V X c := by
  rcases c with _ | ⟨⟨s, A⟩ | e⟩
  · exact Iff.rfl
  · cases s with
    | pos => exact forall_congr' fun x => uEval_lift V X A x
    | neg => exact forall_congr' fun x => not_congr (uEval_lift V X A x)
    | wrej => exact exists_congr fun x => not_congr (uEval_lift V X A x)
    | wass => exact exists_congr fun x => uEval_lift V X A x
  · exact Iff.rfl

/-- **Soundness**: what is derivable from `Γ` in the theory `T` is satisfied by every model
of `T` that satisfies `Γ`. -/
theorem soundness {T : Theory α ε} {Γ : Set (Item α ε)} {c : Concl α ε}
    (h : Deriv T .full Γ c) {ι : Type w} [Nonempty ι] (V : ι → Valuation α)
    (X : ι → ε → Prop) (hT : Respects T V X) (hΓ : ∀ ψ ∈ Γ, Sat V X (.item ψ)) :
    Sat V X c := by
  refine (usat_tr V X c).1 (EML.soundness_universal
    (h.toEML (Item.tr '' Γ ∪ Axioms T) (fun ψ hψ => Or.inl ⟨ψ, hψ, rfl⟩)
      Set.subset_union_right) (joint V X) ?_)
  rintro _ (⟨ψ, hψ, rfl⟩ | ⟨p, q, r, hr, rfl⟩)
  · exact (usat_tr V X (.item ψ)).2 (hΓ ψ hψ)
  · have key := hT p q r hr
    cases r with
    | none =>
      exact fun x hpq => key x ((p.holds_tr V X x).1 hpq.1) ((q.holds_tr V X x).1 hpq.2)
    | some r =>
      exact fun x hpq => hpq.2 ((r.holds_tr V X x).2
        (key x ((p.holds_tr V X x).1 hpq.1.1) ((q.holds_tr V X x).1 hpq.1.2)))

/-- A set of items with a model is consistent. -/
theorem consistent_of_model {T : Theory α ε} {Γ : Set (Item α ε)} {ι : Type w} [Nonempty ι]
    (V : ι → Valuation α) (X : ι → ε → Prop) (hT : Respects T V X)
    (hΓ : ∀ ψ ∈ Γ, Sat V X (.item ψ)) : Consistent T Γ :=
  fun h => soundness h V X hT hΓ

end Multilateral.Expressive
