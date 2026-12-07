/-
EML with further attitude expressions: completeness for theories with counterparts.

A theory *has counterparts* if every primitive attitude expression `e` comes with a sentence
`cp e` and rules passing from `e` to `+cp e` and back, as disapproval of an act comes with
the sentence saying that the act is wrong. For such theories the calculus is complete for
the models of `Multilateral.Expressive.Soundness`. The proof reduces to the completeness of
EML: replace each attitude expression by the strong assertion of its counterpart, and add
the rules of the theory as premisses.
-/
import Multilateral.Expressive.Soundness
import Multilateral.EML.Completeness

namespace Multilateral.Expressive

open Multilateral.EML
open Multilateral.EML.Formula

universe u

variable {α ε : Type u}

/-- Counterparts for a theory: a sentence `cp e` for every primitive attitude expression
`e`, with an introduction rule from `e` to `+cp e` and an elimination rule back. -/
structure Counterparts (T : Theory α ε) where
  /-- The sentence whose strong assertion is interderivable with the expression. -/
  cp : ε → Formula α
  /-- From the expression to the assertion. -/
  intro : ∀ e, T.rule (.ex e) (.ex e) (some (.pos (cp e)))
  /-- From the assertion to the expression. -/
  elim : ∀ e, T.rule (.pos (cp e)) (.pos (cp e)) (some (.ex e))

namespace Counterparts

variable {T : Theory α ε} (K : Counterparts T)

/-- The sentence for a literal. -/
def lit : Lit α ε → Formula α
  | .ex e => K.cp e
  | .pos A => A

/-- The EML premiss that stands for a rule. -/
def axiomOf (p q : Lit α ε) : Option (Lit α ε) → SFormula α
  | none => ⊟(K.lit p ⋏ K.lit q)
  | some r => ⊹((K.lit p ⋏ K.lit q) ⇒ K.lit r)

/-- The EML premisses that stand for a set of items: its signed sentences, the assertions of
the counterparts of its attitude expressions, and the rules of the theory. -/
def sigma (Γ : Set (Item α ε)) : Set (SFormula α) :=
  {φ | Item.sf φ ∈ Γ} ∪ {φ | ∃ e, Item.ex e ∈ Γ ∧ φ = ⊹K.cp e} ∪
    {φ | ∃ p q r, T.rule p q r ∧ φ = K.axiomOf p q r}

variable {m : Mode} {Γ : Set (Item α ε)}

theorem toPos (p : Lit α ε) (h : Deriv T m Γ (.item p.item)) :
    Deriv T m Γ (.item (.sf (⊹K.lit p))) := by
  cases p with
  | ex e => exact Deriv.thy (K.intro e) h h
  | pos A => exact h

theorem ofPos (p : Lit α ε) (h : Deriv T m Γ (.item (.sf (⊹K.lit p)))) :
    Deriv T m Γ (.item p.item) := by
  cases p with
  | ex e => exact Deriv.thy (K.elim e) h h
  | pos A => exact h

/-- The premiss that stands for a rule is derivable from no premisses. -/
theorem deriv_axiomOf {p q : Lit α ε} {r : Option (Lit α ε)} (hr : T.rule p q r) :
    Deriv T m Γ (.item (.sf (K.axiomOf p q r))) := by
  cases r with
  | none =>
    refine Deriv.sr1s (Set.empty_subset Γ) StrongSet.empty ?_
    exact Deriv.thy hr (K.ofPos p (Deriv.andE1 (Deriv.hyp _ _)))
      (K.ofPos q (Deriv.andE2 (Deriv.hyp _ _)))
  | some r =>
    refine Deriv.posNegI (Deriv.sr1s (Set.empty_subset Γ) StrongSet.empty ?_)
    have hpq : Deriv T .free (insert (Item.sf (⊹((K.lit p ⋏ K.lit q) ⋏ ∼(K.lit r)))) ∅)
        (.item (.sf (⊹(K.lit p ⋏ K.lit q)))) := Deriv.andE1 (Deriv.hyp _ _)
    have hr' : Deriv T .free (insert (Item.sf (⊹((K.lit p ⋏ K.lit q) ⋏ ∼(K.lit r)))) ∅)
        (.item r.item) :=
      Deriv.thy hr (K.ofPos p (Deriv.andE1 hpq)) (K.ofPos q (Deriv.andE2 hpq))
    exact Deriv.strongRej (K.toPos r hr') (Deriv.posNegE (Deriv.andE2 (Deriv.hyp _ _)))

/-- Everything in `sigma Γ` is derivable from `Γ`. -/
theorem deriv_sigma : ∀ ψ ∈ K.sigma Γ, Deriv T m Γ (.item (.sf ψ)) := by
  rintro ψ ((hψ | ⟨e, he, rfl⟩) | ⟨p, q, r, hr, rfl⟩)
  · exact Deriv.ax hψ
  · exact K.toPos (.ex e) (Deriv.ax he)
  · exact K.deriv_axiomOf hr

theorem holds_iff {ι : Type u} (V : ι → Valuation α) (p : Lit α ε) (x : ι) :
    p.Holds V (fun y e => (K.cp e).uEval V y) x ↔ (K.lit p).uEval V x := by
  cases p <;> exact Iff.rfl

include K in
/-- **Model existence**: a consistent set of items has a model. -/
theorem model_existence (hc : Consistent T Γ) :
    ∃ (ι : Type u) (_ : Nonempty ι) (V : ι → Valuation α) (X : ι → ε → Prop),
      Respects T V X ∧ ∀ ψ ∈ Γ, Sat V X (.item ψ) := by
  have hc' : EML.Consistent (K.sigma Γ) := fun hb => hc (Deriv.trans_bot K.deriv_sigma hb)
  obtain ⟨ι, hne, V, hV⟩ := EML.model_existence_universal hc'
  refine ⟨ι, hne, V, fun y e => (K.cp e).uEval V y, ?_, ?_⟩
  · intro p q r hr x hp hq
    have hax := hV (K.axiomOf p q r) (Or.inr ⟨p, q, r, hr, rfl⟩)
    rw [K.holds_iff] at hp hq
    cases r with
    | none => exact hax x ⟨hp, hq⟩
    | some r =>
      show r.Holds V _ x
      rw [K.holds_iff]
      by_contra hn
      exact hax x ⟨⟨hp, hq⟩, hn⟩
  · rintro (φ | e) hψ
    · exact hV φ (Or.inl (Or.inl hψ))
    · exact hV (⊹K.cp e) (Or.inl (Or.inr ⟨e, hψ, rfl⟩))

/-- No universal model satisfies a signed sentence and its contradictory. -/
theorem _root_.Multilateral.EML.usat_contra {ι : Type u} {V : ι → Valuation α} {φ : SFormula α}
    (h₁ : USat V (EML.Concl.sf φ)) (h₂ : USat V (EML.Concl.sf φ.contra)) : False := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => obtain ⟨x, hx⟩ := h₂; exact hx (h₁ x)
  | neg => obtain ⟨x, hx⟩ := h₂; exact h₁ x hx
  | wrej => obtain ⟨x, hx⟩ := h₁; exact hx (h₂ x)
  | wass => obtain ⟨x, hx⟩ := h₁; exact h₂ x hx

include K in
/-- **Completeness** for a theory with counterparts: what is satisfied by every model of
the theory that satisfies `Γ` is derivable from `Γ`. -/
theorem completeness {c : Concl α ε}
    (h : ∀ (ι : Type u) (_ : Nonempty ι) (V : ι → Valuation α) (X : ι → ε → Prop),
      Respects T V X → (∀ ψ ∈ Γ, Sat V X (.item ψ)) → Sat V X c) :
    Deriv T .full Γ c := by
  -- The case of a signed sentence, used twice.
  have signed : ∀ φ : SFormula α,
      (∀ (ι : Type u) (_ : Nonempty ι) (V : ι → Valuation α) (X : ι → ε → Prop),
        Respects T V X → (∀ ψ ∈ Γ, Sat V X (.item ψ)) → USat V (EML.Concl.sf φ)) →
      Deriv T .full Γ (.item (.sf φ)) := by
    intro φ hφ
    refine Deriv.raa ?_
    by_contra hc
    obtain ⟨ι, hne, V, X, hT, hΓ⟩ := K.model_existence hc
    exact usat_contra (hφ ι hne V X hT fun ψ hψ => hΓ ψ (Or.inr hψ)) (hΓ _ (Or.inl rfl))
  rcases c with _ | ⟨φ | e⟩
  · by_contra hc
    obtain ⟨ι, hne, V, X, hT, hΓ⟩ := K.model_existence hc
    exact h ι hne V X hT hΓ
  · exact signed φ h
  · refine K.ofPos (.ex e) (signed (⊹K.cp e) fun ι hne V X hT hΓ x => ?_)
    exact hT _ _ _ (K.intro e) x (h ι hne V X hT hΓ x) (h ι hne V X hT hΓ x)

include K in
/-- For a theory with counterparts the calculus is sound and complete. -/
theorem deriv_iff {c : Concl α ε} :
    Deriv T .full Γ c ↔
      ∀ (ι : Type u) (_ : Nonempty ι) (V : ι → Valuation α) (X : ι → ε → Prop),
        Respects T V X → (∀ ψ ∈ Γ, Sat V X (.item ψ)) → Sat V X c :=
  ⟨fun h ι hne V X hT hΓ => by have := hne; exact soundness h V X hT hΓ, K.completeness⟩

end Counterparts

end Multilateral.Expressive
