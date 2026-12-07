/-
EML with further attitude expressions: the calculus.

Source: L. Incurvati and J. J. Schlöder, *Reasoning with Attitude* (OUP 2023), Chapters 5
and 6.

Chapters 5 and 6 extend the multilateral framework "by taking further linguistically
observable attitudes as primitive" (p. 150): disapproval and approval of acts in Chapter 5,
and hope, fear, desire and regret in Chapter 6. The new attitude expressions do not embed.
Vocabulary such as *wrong* is given its meaning by rules that pass between a primitive
attitude expression and the strong assertion of a sentence, and the attitude expressions
are related to one another by coordination principles.

Both chapters follow the same recipe, so they are formalized as instances of one calculus:
EML together with a *theory*, a set of rules among primitive attitude expressions and
strong assertions.

A choice the book leaves open. The book does not say whether the new rules may be used in
the starred subderivations of (SR₁*) and (SR₂*), nor whether a primitive attitude expression
may be a premiss of one. Here both are allowed. This follows §5.5, where the inference
from a moral premiss is said to preserve evidence and expressions such as *Lying? Boo!* are
said to "have the same status as expressions of belief towards *Lying is wrong*" (p. 161).
-/
import Multilateral.EML.DerivedRules

namespace Multilateral.Expressive

open Multilateral.EML
open Multilateral.EML.Formula

universe u

/-- A premiss or conclusion of a derivation: a signed sentence of EML, or a primitive
attitude expression. Primitive attitude expressions do not embed: they are not sentences
and carry no sign. -/
inductive Item (α ε : Type u) : Type u
  /-- A signed sentence. -/
  | sf : SFormula α → Item α ε
  /-- A primitive attitude expression. -/
  | ex : ε → Item α ε

/-- What can stand at the root of a derivation: an item or absurdity `⊥`. -/
inductive Concl (α ε : Type u) : Type u
  | bot : Concl α ε
  | item : Item α ε → Concl α ε

instance {α ε : Type u} : Coe (SFormula α) (Item α ε) := ⟨Item.sf⟩
instance {α ε : Type u} : Coe (Item α ε) (Concl α ε) := ⟨Concl.item⟩

/-- A signed sentence as an item. -/
scoped notation "⌜" φ "⌝" => Item.sf φ

/-- What the rules of a theory relate: a primitive attitude expression, or the strong
assertion of a sentence. -/
inductive Lit (α ε : Type u) : Type u
  /-- A primitive attitude expression. -/
  | ex : ε → Lit α ε
  /-- The strong assertion `+A`. -/
  | pos : Formula α → Lit α ε

namespace Lit

variable {α ε : Type u}

/-- A literal as an item. -/
def item : Lit α ε → Item α ε
  | .ex e => .ex e
  | .pos A => .sf (⊹A)

/-- The conclusion of a rule: a literal, or absurdity. -/
def concl : Option (Lit α ε) → Concl α ε
  | none => .bot
  | some l => .item l.item

end Lit

/-- A theory of attitude expressions: `rule p q r` says that from `p` and `q` one may infer
`r`, where `r = none` stands for absurdity. A rule with one premiss `p` is given as
`rule p p r`. -/
structure Theory (α ε : Type u) : Type u where
  /-- The rules of the theory. -/
  rule : Lit α ε → Lit α ε → Option (Lit α ε) → Prop

variable {α ε : Type u}

/-- An item may be a premiss of a starred subderivation if it is a strongly asserted or
strongly rejected sentence, or a primitive attitude expression. -/
def Item.Strong : Item α ε → Prop
  | .sf φ => φ.Strong
  | .ex _ => True

/-- A set of items all of which may be premisses of a starred subderivation. -/
def StrongSet (Γ : Set (Item α ε)) : Prop := ∀ φ ∈ Γ, φ.Strong

theorem StrongSet.empty : StrongSet (∅ : Set (Item α ε)) :=
  fun _ h => absurd h (Set.notMem_empty _)

theorem StrongSet.insert {Γ : Set (Item α ε)} {φ : Item α ε} (h : StrongSet Γ)
    (hφ : φ.Strong) : StrongSet (insert φ Γ) := by
  rintro ψ (rfl | hψ)
  · exact hφ
  · exact h ψ hψ

/-- Derivability in EML extended by the theory `T`. The first twenty-one rules are those of
EML (Figure 4.3); the last applies a rule of the theory. -/
inductive Deriv (T : Theory α ε) : Mode → Set (Item α ε) → Concl α ε → Prop
  /-- A premiss may be used. -/
  | ax {m : Mode} {Γ : Set (Item α ε)} {φ : Item α ε} : φ ∈ Γ → Deriv T m Γ φ
  /-- (Strong Rejection) -/
  | strongRej {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m Γ (⊹A) → Deriv T m Γ (⊟A) → Deriv T m Γ .bot
  /-- (SR₁*) -/
  | sr1s {m : Mode} {Γ Δ : Set (Item α ε)} {A : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv T .free (insert (⊹A : Item α ε) Δ) .bot →
      Deriv T m Γ (⊟A)
  /-- (SR₂*) -/
  | sr2s {m : Mode} {Γ Δ : Set (Item α ε)} {A : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv T .free (insert (⊟A : Item α ε) Δ) .bot →
      Deriv T m Γ (⊹A)
  /-- (Weak Rejection) -/
  | weakRej {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m Γ (⊹A) → Deriv T m Γ (⊖A) → Deriv T m Γ .bot
  /-- (SR₁) -/
  | sr1 {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m (insert (⊹A : Item α ε) Γ) .bot → Deriv T m Γ (⊖A)
  /-- (SR₂) -/
  | sr2 {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m (insert (⊖A : Item α ε) Γ) .bot → Deriv T m Γ (⊹A)
  /-- (Weak Assertion) -/
  | weakAss {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m Γ (⊕A) → Deriv T m Γ (⊟A) → Deriv T m Γ .bot
  /-- (SR₃) -/
  | sr3 {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m (insert (⊕A : Item α ε) Γ) .bot → Deriv T m Γ (⊟A)
  /-- (SR₄) -/
  | sr4 {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m (insert (⊟A : Item α ε) Γ) .bot → Deriv T m Γ (⊕A)
  /-- (+◇I.) -/
  | posDiaI {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m Γ (⊕A) → Deriv T m Γ (⊹◇A)
  /-- (+◇E.): a `◇`-elimination, not available in mode `free`. -/
  | posDiaE {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T .full Γ (⊹◇A) → Deriv T .full Γ (⊕A)
  /-- (⊕◇I.) -/
  | wassDiaI {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m Γ (⊕A) → Deriv T m Γ (⊕◇A)
  /-- (⊕◇E.): a `◇`-elimination, not available in mode `free`. -/
  | wassDiaE {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T .full Γ (⊕◇A) → Deriv T .full Γ (⊕A)
  /-- (−¬I.) -/
  | negNegI {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m Γ (⊹A) → Deriv T m Γ (⊟∼A)
  /-- (−¬E.) -/
  | negNegE {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m Γ (⊟∼A) → Deriv T m Γ (⊹A)
  /-- (+¬I.) -/
  | posNegI {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m Γ (⊟A) → Deriv T m Γ (⊹∼A)
  /-- (+¬E.) -/
  | posNegE {m : Mode} {Γ : Set (Item α ε)} {A : Formula α} :
      Deriv T m Γ (⊹∼A) → Deriv T m Γ (⊟A)
  /-- (+∧I.) -/
  | andI {m : Mode} {Γ : Set (Item α ε)} {A B : Formula α} :
      Deriv T m Γ (⊹A) → Deriv T m Γ (⊹B) → Deriv T m Γ (⊹(A ⋏ B))
  /-- (+∧E.₁) -/
  | andE1 {m : Mode} {Γ : Set (Item α ε)} {A B : Formula α} :
      Deriv T m Γ (⊹(A ⋏ B)) → Deriv T m Γ (⊹A)
  /-- (+∧E.₂) -/
  | andE2 {m : Mode} {Γ : Set (Item α ε)} {A B : Formula α} :
      Deriv T m Γ (⊹(A ⋏ B)) → Deriv T m Γ (⊹B)
  /-- A rule of the theory. -/
  | thy {m : Mode} {Γ : Set (Item α ε)} {p q : Lit α ε} {r : Option (Lit α ε)} :
      T.rule p q r → Deriv T m Γ p.item → Deriv T m Γ q.item → Deriv T m Γ (Lit.concl r)

/-- A set of items is consistent in the theory `T` if it does not derive absurdity. -/
def Consistent (T : Theory α ε) (Γ : Set (Item α ε)) : Prop := ¬ Deriv T .full Γ .bot

namespace Deriv

variable {T : Theory α ε} {m : Mode} {Γ Γ' : Set (Item α ε)} {A : Formula α}
  {φ : SFormula α} {c : Concl α ε}

/-- Weakening. -/
theorem weaken (h : Deriv T m Γ c) (hΓ : Γ ⊆ Γ') : Deriv T m Γ' c := by
  induction h generalizing Γ' with
  | ax hφ => exact ax (hΓ hφ)
  | strongRej _ _ ih₁ ih₂ => exact strongRej (ih₁ hΓ) (ih₂ hΓ)
  | sr1s hΔ hs h _ => exact sr1s (hΔ.trans hΓ) hs h
  | sr2s hΔ hs h _ => exact sr2s (hΔ.trans hΓ) hs h
  | weakRej _ _ ih₁ ih₂ => exact weakRej (ih₁ hΓ) (ih₂ hΓ)
  | sr1 _ ih => exact sr1 (ih (Set.insert_subset_insert hΓ))
  | sr2 _ ih => exact sr2 (ih (Set.insert_subset_insert hΓ))
  | weakAss _ _ ih₁ ih₂ => exact weakAss (ih₁ hΓ) (ih₂ hΓ)
  | sr3 _ ih => exact sr3 (ih (Set.insert_subset_insert hΓ))
  | sr4 _ ih => exact sr4 (ih (Set.insert_subset_insert hΓ))
  | posDiaI _ ih => exact posDiaI (ih hΓ)
  | posDiaE _ ih => exact posDiaE (ih hΓ)
  | wassDiaI _ ih => exact wassDiaI (ih hΓ)
  | wassDiaE _ ih => exact wassDiaE (ih hΓ)
  | negNegI _ ih => exact negNegI (ih hΓ)
  | negNegE _ ih => exact negNegE (ih hΓ)
  | posNegI _ ih => exact posNegI (ih hΓ)
  | posNegE _ ih => exact posNegE (ih hΓ)
  | andI _ _ ih₁ ih₂ => exact andI (ih₁ hΓ) (ih₂ hΓ)
  | andE1 _ ih => exact andE1 (ih hΓ)
  | andE2 _ ih => exact andE2 (ih hΓ)
  | thy hr _ _ ih₁ ih₂ => exact thy hr (ih₁ hΓ) (ih₂ hΓ)

/-- Weakening by one premiss. -/
theorem weaken_insert (h : Deriv T m Γ c) (ψ : Item α ε) : Deriv T m (insert ψ Γ) c :=
  h.weaken (Set.subset_insert ψ Γ)

/-- The first premiss of a context is derivable. -/
theorem hyp (ψ : Item α ε) (Γ : Set (Item α ε)) : Deriv T m (insert ψ Γ) ψ :=
  ax (Set.mem_insert ψ Γ)

private theorem lift {m₀ : Mode} (h : Deriv T m₀ Γ c) (hm : m₀ = .free) : Deriv T m Γ c := by
  induction h with
  | ax hφ => exact ax hφ
  | strongRej _ _ ih₁ ih₂ => exact strongRej (ih₁ hm) (ih₂ hm)
  | sr1s hΔ hs h _ => exact sr1s hΔ hs h
  | sr2s hΔ hs h _ => exact sr2s hΔ hs h
  | weakRej _ _ ih₁ ih₂ => exact weakRej (ih₁ hm) (ih₂ hm)
  | sr1 _ ih => exact sr1 (ih hm)
  | sr2 _ ih => exact sr2 (ih hm)
  | weakAss _ _ ih₁ ih₂ => exact weakAss (ih₁ hm) (ih₂ hm)
  | sr3 _ ih => exact sr3 (ih hm)
  | sr4 _ ih => exact sr4 (ih hm)
  | posDiaI _ ih => exact posDiaI (ih hm)
  | posDiaE _ _ => cases hm
  | wassDiaI _ ih => exact wassDiaI (ih hm)
  | wassDiaE _ _ => cases hm
  | negNegI _ ih => exact negNegI (ih hm)
  | negNegE _ ih => exact negNegE (ih hm)
  | posNegI _ ih => exact posNegI (ih hm)
  | posNegE _ ih => exact posNegE (ih hm)
  | andI _ _ ih₁ ih₂ => exact andI (ih₁ hm) (ih₂ hm)
  | andE1 _ ih => exact andE1 (ih hm)
  | andE2 _ ih => exact andE2 (ih hm)
  | thy hr _ _ ih₁ ih₂ => exact thy hr (ih₁ hm) (ih₂ hm)

/-- A derivation without `◇`-eliminations is a derivation in any mode. -/
theorem ofFree (h : Deriv T .free Γ c) : Deriv T m Γ c := lift h rfl

/-! ### EML inside the extended calculus -/

/-- An EML conclusion as a conclusion of the extended calculus. -/
def _root_.Multilateral.Expressive.Concl.ofEML : EML.Concl α → Concl α ε
  | .bot => .bot
  | .sf φ => .item (.sf φ)

/-- Every EML derivation is a derivation in the extended calculus. -/
theorem ofEML {Δ : Set (SFormula α)} {c : EML.Concl α} (h : EML.Deriv m Δ c) :
    ∀ Γ : Set (Item α ε), (∀ ψ ∈ Δ, Item.sf ψ ∈ Γ) → Deriv T m Γ (Concl.ofEML c) := by
  -- The strong subcontext of a starred subderivation, carried over.
  have star : ∀ {Δ₀ Δ : Set (SFormula α)} {Γ : Set (Item α ε)}, Δ₀ ⊆ Δ → EML.StrongSet Δ₀ →
      (∀ ψ ∈ Δ, Item.sf ψ ∈ Γ) →
      (Item.sf '' Δ₀ : Set (Item α ε)) ⊆ Γ ∧ StrongSet (Item.sf '' Δ₀ : Set (Item α ε)) := by
    intro Δ₀ Δ Γ hΔ hs hΓ
    refine ⟨?_, ?_⟩
    · rintro _ ⟨ψ, hψ, rfl⟩
      exact hΓ ψ (hΔ hψ)
    · rintro _ ⟨ψ, hψ, rfl⟩
      exact hs ψ hψ
  have ins : ∀ {Δ : Set (SFormula α)} {Γ : Set (Item α ε)} (χ : SFormula α),
      (∀ ψ ∈ Δ, Item.sf ψ ∈ Γ) → ∀ ψ ∈ insert χ Δ, Item.sf ψ ∈ insert (Item.sf χ) Γ := by
    rintro Δ Γ χ hΓ ψ (rfl | hψ)
    · exact Or.inl rfl
    · exact Or.inr (hΓ ψ hψ)
  have img : ∀ {Δ₀ : Set (SFormula α)} (χ : SFormula α),
      ∀ ψ ∈ insert χ Δ₀, Item.sf ψ ∈ insert (Item.sf χ : Item α ε) (Item.sf '' Δ₀) := by
    rintro Δ₀ χ ψ (rfl | hψ)
    · exact Or.inl rfl
    · exact Or.inr ⟨ψ, hψ, rfl⟩
  induction h with
  | ax hφ => exact fun Γ hΓ => ax (hΓ _ hφ)
  | strongRej _ _ ih₁ ih₂ => exact fun Γ hΓ => strongRej (ih₁ Γ hΓ) (ih₂ Γ hΓ)
  | sr1s hΔ hs _ ih =>
    intro Γ hΓ
    obtain ⟨hsub, hstr⟩ := star hΔ hs hΓ
    exact sr1s hsub hstr (ih _ (img _))
  | sr2s hΔ hs _ ih =>
    intro Γ hΓ
    obtain ⟨hsub, hstr⟩ := star hΔ hs hΓ
    exact sr2s hsub hstr (ih _ (img _))
  | weakRej _ _ ih₁ ih₂ => exact fun Γ hΓ => weakRej (ih₁ Γ hΓ) (ih₂ Γ hΓ)
  | sr1 _ ih => exact fun Γ hΓ => sr1 (ih _ (ins _ hΓ))
  | sr2 _ ih => exact fun Γ hΓ => sr2 (ih _ (ins _ hΓ))
  | weakAss _ _ ih₁ ih₂ => exact fun Γ hΓ => weakAss (ih₁ Γ hΓ) (ih₂ Γ hΓ)
  | sr3 _ ih => exact fun Γ hΓ => sr3 (ih _ (ins _ hΓ))
  | sr4 _ ih => exact fun Γ hΓ => sr4 (ih _ (ins _ hΓ))
  | posDiaI _ ih => exact fun Γ hΓ => posDiaI (ih Γ hΓ)
  | posDiaE _ ih => exact fun Γ hΓ => posDiaE (ih Γ hΓ)
  | wassDiaI _ ih => exact fun Γ hΓ => wassDiaI (ih Γ hΓ)
  | wassDiaE _ ih => exact fun Γ hΓ => wassDiaE (ih Γ hΓ)
  | negNegI _ ih => exact fun Γ hΓ => negNegI (ih Γ hΓ)
  | negNegE _ ih => exact fun Γ hΓ => negNegE (ih Γ hΓ)
  | posNegI _ ih => exact fun Γ hΓ => posNegI (ih Γ hΓ)
  | posNegE _ ih => exact fun Γ hΓ => posNegE (ih Γ hΓ)
  | andI _ _ ih₁ ih₂ => exact fun Γ hΓ => andI (ih₁ Γ hΓ) (ih₂ Γ hΓ)
  | andE1 _ ih => exact fun Γ hΓ => andE1 (ih Γ hΓ)
  | andE2 _ ih => exact fun Γ hΓ => andE2 (ih Γ hΓ)

/-! ### Reductio and cut for signed sentences -/

/-- The four Smileian reductio rules as one: to derive `φ`, derive absurdity from its
contradictory. -/
theorem raa (h : Deriv T m (insert (Item.sf φ.contra) Γ) .bot) :
    Deriv T m Γ (.item (.sf φ)) := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact sr2 h
  | neg => exact sr3 h
  | wrej => exact sr1 h
  | wass => exact sr4 h

/-- Contradictories are jointly absurd. -/
theorem contradiction (h₁ : Deriv T m Γ (.item (.sf φ))) (h₂ : Deriv T m Γ (.item (.sf φ.contra))) :
    Deriv T m Γ .bot := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact weakRej h₁ h₂
  | neg => exact weakAss h₂ h₁
  | wrej => exact weakRej h₂ h₁
  | wass => exact weakAss h₁ h₂

/-- Cut into absurdity on a signed sentence. -/
theorem cut_bot (h₁ : Deriv T m Γ (.item (.sf φ))) (h₂ : Deriv T m (insert (Item.sf φ) Γ) .bot) :
    Deriv T m Γ .bot := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact weakRej h₁ (sr1 h₂)
  | neg => exact weakAss (sr4 h₂) h₁
  | wrej => exact weakRej (sr2 h₂) h₁
  | wass => exact weakAss h₁ (sr3 h₂)

/-- If the signed sentences in `Δ` are derivable from `Γ` and `Δ` is absurd in EML, then
`Γ` is absurd. -/
theorem trans_bot {Δ : Set (SFormula α)} (h₁ : ∀ ψ ∈ Δ, Deriv T m Γ (.item (.sf ψ)))
    (h₂ : EML.Deriv m Δ .bot) : Deriv T m Γ .bot := by
  obtain ⟨Δ₀, hΔ₀, hfin, d⟩ := h₂.finite_support
  have d' : Deriv T m (Item.sf '' Δ₀ : Set (Item α ε)) .bot :=
    ofEML d _ fun ψ hψ => ⟨ψ, hψ, rfl⟩
  suffices key : ∀ Γ' : Set (Item α ε), Γ ⊆ Γ' →
      Deriv T m ((Item.sf '' Δ₀ : Set (Item α ε)) ∪ Γ') .bot → Deriv T m Γ' .bot from
    key Γ subset_rfl (d'.weaken Set.subset_union_left)
  clear d' d
  induction Δ₀, hfin using Set.Finite.induction_on with
  | empty => intro Γ' _ d; simpa using d
  | @insert ψ S _ _ ih =>
    intro Γ' hΓ' d
    have hψ : Deriv T m Γ' (.item (.sf ψ)) := (h₁ ψ (hΔ₀ (Set.mem_insert ψ S))).weaken hΓ'
    refine cut_bot hψ (ih ((Set.subset_insert ψ S).trans hΔ₀) (insert (Item.sf ψ) Γ')
      (hΓ'.trans (Set.subset_insert _ Γ')) (d.weaken ?_))
    rintro χ (⟨ξ, hξ, rfl⟩ | hχ)
    · rcases hξ with rfl | hξ
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨ξ, hξ, rfl⟩
    · exact Or.inr (Or.inr hχ)

/-- **EML reasoning inside the extended calculus**: a signed sentence that follows in EML
from derivable signed sentences is derivable. -/
theorem eml {Δ : Set (SFormula α)} (h₁ : ∀ ψ ∈ Δ, Deriv T m Γ (.item (.sf ψ)))
    (h₂ : EML.Deriv m Δ (EML.Concl.sf φ)) : Deriv T m Γ (.item (.sf φ)) := by
  refine raa (trans_bot (Δ := insert φ.contra Δ) ?_ ?_)
  · rintro ψ (rfl | hψ)
    · exact hyp _ _
    · exact (h₁ ψ hψ).weaken_insert _
  · exact EML.Deriv.contradiction (h₂.weaken_insert _) (EML.Deriv.hyp _ _)

end Deriv

end Multilateral.Expressive
