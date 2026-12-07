/-
Multilateral logic with conditionals: the calculus.

Source: *Reasoning with Attitude*, §8.1–8.3 and §8.7 (pp. 231–232, 238, 243–245, 264).

The book states its conditional proof rules with side conditions phrased in terms of the
premisses "used" in a subderivation. Here the premisses made available in a subderivation
are listed explicitly:

* asserted sentences `+C` for which `𝕊A ⊢ 𝕊C`, as the side condition requires;
* conditional speech acts derivable in the surrounding context. The book's derivations
  use these inside conditional proofs without comment (pp. 239, 250).

Nothing else from the surrounding context is available in the subderivation.
-/
import Multilateral.Cond.Syntax

namespace Multilateral.Cond

universe u

variable {α : Type u}

open Formula

/-- A choice among the options the chapter considers. -/
structure System : Type where
  /-- The modus ponens rules for conditional speech acts may be used in starred
  subderivations. True for content conditionals (§8.7, first option). -/
  mpStar : Bool
  /-- The subderivation of a conditional proof rule must itself be starred. True for
  content conditionals (§8.7, first option). -/
  cpStar : Bool
  /-- The rules for conditional speech acts are present for all four force markers. If
  false, only those for conditional strong assertion are present. -/
  allSigns : Bool

/-- Content conditionals (§8.7, first option). -/
def content : System := { mpStar := true, cpStar := true, allSigns := true }

/-- Inferential conditionals (§8.7, second option). -/
def inferential : System := { mpStar := false, cpStar := false, allSigns := true }

/-- The rules as first stated in §8.1–8.3: conditional proof unrestricted and modus ponens
usable in Smileian reductio*, as on p. 232. -/
def initial : System := { mpStar := true, cpStar := false, allSigns := true }

/-- The same calculus with only the rules for conditional strong assertion. -/
def System.positive (S : System) : System := { S with allSigns := false }

/-- Derivability. `Deriv S starred Γ c`: `c` is derivable from `Γ` in the calculus `S`,
using only rules allowed in starred subderivations if `starred` is true. -/
inductive Deriv (S : System) : Bool → Set (Item α) → Concl α → Prop
  /-- A premiss may be used. -/
  | ax {st : Bool} {Γ : Set (Item α)} {φ : Item α} : φ ∈ Γ → Deriv S st Γ φ
  /-- (Strong Rejection) -/
  | strongRej {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊹A) → Deriv S st Γ (⊟A) → Deriv S st Γ .bot
  /-- (SR₁*) -/
  | sr1s {st : Bool} {Γ Δ : Set (Item α)} {A : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv S true (insert (⊹A) Δ) .bot → Deriv S st Γ (⊟A)
  /-- (SR₂*) -/
  | sr2s {st : Bool} {Γ Δ : Set (Item α)} {A : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv S true (insert (⊟A) Δ) .bot → Deriv S st Γ (⊹A)
  /-- (Weak Rejection) -/
  | weakRej {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊹A) → Deriv S st Γ (⊖A) → Deriv S st Γ .bot
  /-- (SR₁) -/
  | sr1 {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st (insert (⊹A) Γ) .bot → Deriv S st Γ (⊖A)
  /-- (SR₂) -/
  | sr2 {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st (insert (⊖A) Γ) .bot → Deriv S st Γ (⊹A)
  /-- (Weak Assertion) -/
  | weakAss {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊕A) → Deriv S st Γ (⊟A) → Deriv S st Γ .bot
  /-- (SR₃) -/
  | sr3 {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st (insert (⊕A) Γ) .bot → Deriv S st Γ (⊟A)
  /-- (SR₄) -/
  | sr4 {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st (insert (⊟A) Γ) .bot → Deriv S st Γ (⊕A)
  /-- (−¬I.) -/
  | negNegI {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊹A) → Deriv S st Γ (⊟∼A)
  /-- (−¬E.) -/
  | negNegE {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊟∼A) → Deriv S st Γ (⊹A)
  /-- (+¬I.) -/
  | posNegI {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊟A) → Deriv S st Γ (⊹∼A)
  /-- (+¬E.) -/
  | posNegE {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊹∼A) → Deriv S st Γ (⊟A)
  /-- (+∧I.) -/
  | andI {st : Bool} {Γ : Set (Item α)} {A B : Formula α} :
      Deriv S st Γ (⊹A) → Deriv S st Γ (⊹B) → Deriv S st Γ (⊹(A ⋏ B))
  /-- (+∧E.₁) -/
  | andE1 {st : Bool} {Γ : Set (Item α)} {A B : Formula α} :
      Deriv S st Γ (⊹(A ⋏ B)) → Deriv S st Γ (⊹A)
  /-- (+∧E.₂) -/
  | andE2 {st : Bool} {Γ : Set (Item α)} {A B : Formula α} :
      Deriv S st Γ (⊹(A ⋏ B)) → Deriv S st Γ (⊹B)
  /-- (+◇I.) -/
  | posDiaI {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊕A) → Deriv S st Γ (⊹◇A)
  /-- (⊕◇I.) -/
  | wassDiaI {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊕A) → Deriv S st Γ (⊕◇A)
  /-- (+◇E.), not available in starred subderivations. -/
  | posDiaE {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊹◇A) → Deriv S false Γ (⊕A)
  /-- (⊕◇E.), not available in starred subderivations. -/
  | wassDiaE {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊕◇A) → Deriv S false Γ (⊕A)
  /-- (⇒MP): from `+A` and a conditional speech act on `A` infer its consequent under the
  corresponding force (pp. 231–232). -/
  | mp {st : Bool} {Γ : Set (Item α)} {m : Mood} {s : Sign} {A B : Formula α}
      (hs : S.allSigns = true ∨ s = .pos) (hst : st = false ∨ S.mpStar = true) :
      Deriv S st Γ (⊹A) → Deriv S st Γ (Item.ca m s A B) → Deriv S st Γ (Item.sf s B)
  /-- (+→I.), (−→I.) and their analogues (p. 238): from a conditional speech act to the
  conditional under the corresponding force. -/
  | condI {st : Bool} {Γ : Set (Item α)} {m : Mood} {s : Sign} {A B : Formula α}
      (hs : S.allSigns = true ∨ s = .pos) :
      Deriv S st Γ (Item.ca m s A B) → Deriv S st Γ (Item.sf s (cond m A B))
  /-- (+→E.), (−→E.) and their analogues (p. 238). -/
  | condE {st : Bool} {Γ : Set (Item α)} {m : Mood} {s : Sign} {A B : Formula α}
      (hs : S.allSigns = true ∨ s = .pos) :
      Deriv S st Γ (Item.sf s (cond m A B)) → Deriv S st Γ (Item.ca m s A B)
  /-- (𝕊/⇒₊), p. 244: supposing `A` and conditionally asserting `B` on `A` commits one to
  supposing `B`. -/
  | supCa {st : Bool} {Γ : Set (Item α)} {m : Mood} {A B : Formula α} :
      Deriv S st Γ (Item.sup m A) → Deriv S st Γ (Item.ca m .pos A B) → Deriv S st Γ (Item.sup m B)
  /-- (𝕊-Inference), pp. 244–245. The subderivation may use `+C` for `C` in `Δ₁`, where
  `𝕊C` is derivable, and for `C` in `Δ₂`, where `+C` is derivable and `C` is factual; the
  latter only in the indicative mood. -/
  | supInf {st : Bool} {Γ : Set (Item α)} {m : Mood} {A B : Formula α}
      (Δ₁ Δ₂ : Set (Formula α)) (h₁ : ∀ C ∈ Δ₁, Deriv S st Γ (Item.sup m C))
      (h₂ : ∀ C ∈ Δ₂, Deriv S st Γ (⊹C)) (hb : ∀ C ∈ Δ₂, C.Boolean)
      (hm : m = .ind ∨ Δ₂ = ∅) :
      Deriv S st Γ (Item.sup m A) →
      Deriv S st (insert (⊹A) ((fun C => ⊹C) '' (Δ₁ ∪ Δ₂))) (⊹B) →
      Deriv S st Γ (Item.sup m B)
  /-- (𝕊-Inference) with absurdity as conclusion. -/
  | supInfBot {st : Bool} {Γ : Set (Item α)} {m : Mood} {A : Formula α}
      (Δ₁ Δ₂ : Set (Formula α)) (h₁ : ∀ C ∈ Δ₁, Deriv S st Γ (Item.sup m C))
      (h₂ : ∀ C ∈ Δ₂, Deriv S st Γ (⊹C)) (hb : ∀ C ∈ Δ₂, C.Boolean)
      (hm : m = .ind ∨ Δ₂ = ∅) :
      Deriv S st Γ (Item.sup m A) →
      Deriv S st (insert (⊹A) ((fun C => ⊹C) '' (Δ₁ ∪ Δ₂))) .bot →
      Deriv S st Γ .bot
  /-- (⇒CP), p. 245: conditional proof for a conditional speech act. The subderivation
  may use `+C` for `C` in `Δ`, where `𝕊A ⊢ 𝕊C`, and the conditional speech acts in `Θ`,
  which are derivable in the surrounding context. -/
  | cp {st : Bool} {Γ : Set (Item α)} {m : Mood} {s : Sign} {A B : Formula α}
      (hs : S.allSigns = true ∨ s = .pos) (Δ : Set (Formula α)) (Θ : Set (Item α))
      (hΔ : ∀ C ∈ Δ, Deriv S st (insert (Item.sup m A) Γ) (Item.sup m C))
      (hΘc : ∀ θ ∈ Θ, θ.IsCa) (hΘ : ∀ θ ∈ Θ, Deriv S st Γ θ) :
      Deriv S (st || S.cpStar) (insert (⊹A) ((fun C => ⊹C) '' Δ ∪ Θ)) (Item.sf s B) →
      Deriv S st Γ (Item.ca m s A B)

/-- Derivability in the calculus `S`. -/
scoped notation:50 Γ:51 " ⊢[" S "] " c:51 => Deriv S false Γ c

namespace Deriv

variable {S : System} {st : Bool} {Γ Γ' : Set (Item α)} {A B : Formula α} {c : Concl α}

/-- Weakening. -/
theorem weaken (h : Deriv S st Γ c) (hΓ : Γ ⊆ Γ') : Deriv S st Γ' c := by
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
  | negNegI _ ih => exact negNegI (ih hΓ)
  | negNegE _ ih => exact negNegE (ih hΓ)
  | posNegI _ ih => exact posNegI (ih hΓ)
  | posNegE _ ih => exact posNegE (ih hΓ)
  | andI _ _ ih₁ ih₂ => exact andI (ih₁ hΓ) (ih₂ hΓ)
  | andE1 _ ih => exact andE1 (ih hΓ)
  | andE2 _ ih => exact andE2 (ih hΓ)
  | posDiaI _ ih => exact posDiaI (ih hΓ)
  | wassDiaI _ ih => exact wassDiaI (ih hΓ)
  | posDiaE _ ih => exact posDiaE (ih hΓ)
  | wassDiaE _ ih => exact wassDiaE (ih hΓ)
  | mp hs hst _ _ ih₁ ih₂ => exact mp hs hst (ih₁ hΓ) (ih₂ hΓ)
  | condI hs _ ih => exact condI hs (ih hΓ)
  | condE hs _ ih => exact condE hs (ih hΓ)
  | supCa _ _ ih₁ ih₂ => exact supCa (ih₁ hΓ) (ih₂ hΓ)
  | supInf Δ₁ Δ₂ _ _ hb hm _ d ih₁ ih₂ ih₃ _ =>
    exact supInf Δ₁ Δ₂ (fun C hC => ih₁ C hC hΓ) (fun C hC => ih₂ C hC hΓ) hb hm (ih₃ hΓ) d
  | supInfBot Δ₁ Δ₂ _ _ hb hm _ d ih₁ ih₂ ih₃ _ =>
    exact supInfBot Δ₁ Δ₂ (fun C hC => ih₁ C hC hΓ) (fun C hC => ih₂ C hC hΓ) hb hm
      (ih₃ hΓ) d
  | cp hs Δ Θ _ hΘc _ d ih₁ ih₂ _ =>
    exact cp hs Δ Θ (fun C hC => ih₁ C hC (Set.insert_subset_insert hΓ)) hΘc
      (fun θ hθ => ih₂ θ hθ hΓ) d

/-- Weakening by one premiss. -/
theorem weaken_insert (h : Deriv S st Γ c) (φ : Item α) : Deriv S st (insert φ Γ) c :=
  h.weaken (Set.subset_insert φ Γ)

/-- The first premiss of a context is derivable. -/
theorem hyp (φ : Item α) (Γ : Set (Item α)) : Deriv S st (insert φ Γ) φ :=
  ax (Set.mem_insert φ Γ)

/-- From absurdity, any assertion follows. -/
theorem exFalso_pos (h : Deriv S st Γ .bot) (A : Formula α) : Deriv S st Γ (⊹A) :=
  sr2 (h.weaken_insert _)

/-- (⊕¬E.) -/
theorem wassNegE (h : Deriv S st Γ (⊕∼A)) : Deriv S st Γ (⊖A) :=
  sr1 (weakAss (h.weaken_insert _) (negNegI (hyp _ _)))

/-- (⊖¬E.) -/
theorem wrejNegE (h : Deriv S st Γ (⊖∼A)) : Deriv S st Γ (⊕A) :=
  sr4 (weakRej (posNegI (hyp _ _)) (h.weaken_insert _))

/-- (+□I.): epistemic strengthening. Uses (⊕◇E.), so it is not available in starred
subderivations. -/
theorem boxI (h : Γ ⊢[S] ⊹A) : Γ ⊢[S] ⊹□A := by
  have h' : insert (⊖∼◇∼A) Γ ⊢[S] ⊖A := wassNegE (wassDiaE (wrejNegE (hyp _ _)))
  have h'' : Γ ⊢[S] ⊹∼◇∼A := sr2 (weakRej (h.weaken_insert _) h')
  exact h''

end Deriv

end Multilateral.Cond
