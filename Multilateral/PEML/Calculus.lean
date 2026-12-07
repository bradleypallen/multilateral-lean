/-
Probabilistic Epistemic Multilateral Logic (PEML): the calculus.

Source: *Reasoning with Attitude*, §9.4–9.6 (pp. 282–289) and §9.8 (p. 294).

PEML adds to EML the operational rules of §9.5, the subalternity principles for the
moderate speech acts, and Moderate Contrariety (p. 289). The comparative rules of §9.8
are included as well. Starred subderivations use no `◇`-elimination, no `▵` rule, and
only premisses signed `+` or `−` (p. 289).
-/
import Multilateral.PEML.Syntax

namespace Multilateral.PEML

universe u

variable {α : Type u}

open Formula

/-- The one choice the book leaves open: whether the introduction rule for the
comparative, (+▵≥I.), may be used in starred subderivations. The book excludes only the
elimination rule (p. 296). -/
structure System : Type where
  /-- (+▵≥I.) may be used in starred subderivations. -/
  geqIStar : Bool

/-- Both comparative rules are excluded from starred subderivations, as all `▵` rules
are. -/
def strict : System := { geqIStar := false }

/-- Only (+▵≥E.) is excluded from starred subderivations, as p. 296 says. -/
def lax : System := { geqIStar := true }

/-- Derivability. `Deriv S starred Γ c`: `c` is derivable from `Γ`, using only rules
allowed in starred subderivations if `starred` is true. -/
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
  /-- (+◇E.) -/
  | posDiaE {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊹◇A) → Deriv S false Γ (⊕A)
  /-- (⊕◇E.) -/
  | wassDiaE {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊕◇A) → Deriv S false Γ (⊕A)
  /-- (Moderate Contrariety), p. 282. -/
  | modContr {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊞A) → Deriv S st Γ (⊠A) → Deriv S st Γ .bot
  /-- (SA₃), p. 282. -/
  | sa3 {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊹A) → Deriv S st Γ (⊞A)
  /-- (SA₃*), p. 282. -/
  | sa3s {st : Bool} {Γ Δ : Set (Item α)} {A B : Formula α} :
      Deriv S st Γ (⊞A) → Δ ⊆ Γ → StrongSet Δ → Deriv S true (insert (⊹A) Δ) (⊹B) →
      Deriv S st Γ (⊞B)
  /-- (SA₃*) with absurdity as conclusion. -/
  | sa3sBot {st : Bool} {Γ Δ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊞A) → Δ ⊆ Γ → StrongSet Δ → Deriv S true (insert (⊹A) Δ) .bot →
      Deriv S st Γ .bot
  /-- (SA₄), p. 282. -/
  | sa4 {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊞A) → Deriv S st Γ (⊕A)
  /-- (SA₄*), p. 282. -/
  | sa4s {st : Bool} {Γ Δ : Set (Item α)} {A B : Formula α} :
      Deriv S st Γ (⊕A) → Δ ⊆ Γ → StrongSet Δ → Deriv S true (insert (⊞A) Δ) (⊞B) →
      Deriv S st Γ (⊕B)
  /-- (SA₄*) with absurdity as conclusion. -/
  | sa4sBot {st : Bool} {Γ Δ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊕A) → Δ ⊆ Γ → StrongSet Δ → Deriv S true (insert (⊞A) Δ) .bot →
      Deriv S st Γ .bot
  /-- (+▵I.), p. 284. -/
  | posProbI {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊞A) → Deriv S false Γ (⊹△A)
  /-- (+▵E.), p. 284. -/
  | posProbE {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊹△A) → Deriv S false Γ (⊞A)
  /-- The rule introducing `▵` under moderate assertion, p. 284. -/
  | massProbI {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊞A) → Deriv S false Γ (⊞△A)
  /-- The rule eliminating `▵` under moderate assertion, p. 284. -/
  | massProbE {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊞△A) → Deriv S false Γ (⊞A)
  /-- (⊕▵I.), p. 285. -/
  | wassProbI {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊞A) → Deriv S false Γ (⊕△A)
  /-- (⊕▵E.), p. 285. -/
  | wassProbE {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊕△A) → Deriv S false Γ (⊞A)
  /-- The rule introducing `◇` under moderate assertion, p. 285. -/
  | massDiaI {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊕A) → Deriv S st Γ (⊞◇A)
  /-- The rule eliminating `◇` under moderate assertion, p. 285. -/
  | massDiaE {Γ : Set (Item α)} {A : Formula α} :
      Deriv S false Γ (⊞◇A) → Deriv S false Γ (⊕A)
  /-- Negation introduction under moderate assertion, p. 286. -/
  | massNegI {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊠A) → Deriv S st Γ (⊞∼A)
  /-- Negation elimination under moderate assertion, p. 286. -/
  | massNegE {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊞∼A) → Deriv S st Γ (⊠A)
  /-- Negation introduction under moderate rejection, p. 286. -/
  | mrejNegI {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊞A) → Deriv S st Γ (⊠∼A)
  /-- Negation elimination under moderate rejection, p. 286. -/
  | mrejNegE {st : Bool} {Γ : Set (Item α)} {A : Formula α} :
      Deriv S st Γ (⊠∼A) → Deriv S st Γ (⊞A)
  /-- (≾MP₊), p. 294. -/
  | cmpMpPos {st : Bool} {Γ : Set (Item α)} {A B : Formula α} :
      Deriv S st Γ (⊹A) → Deriv S st Γ (Item.cmp A B) → Deriv S st Γ (⊹B)
  /-- The modus ponens rule for the comparative under moderate assertion, p. 294. -/
  | cmpMpMass {st : Bool} {Γ : Set (Item α)} {A B : Formula α} :
      Deriv S st Γ (⊞A) → Deriv S st Γ (Item.cmp A B) → Deriv S st Γ (⊞B)
  /-- (≾MP⊕), p. 294. -/
  | cmpMpWass {st : Bool} {Γ : Set (Item α)} {A B : Formula α} :
      Deriv S st Γ (⊕A) → Deriv S st Γ (Item.cmp A B) → Deriv S st Γ (⊕B)
  /-- (≾CP), p. 294. -/
  | cmpCp {st : Bool} {Γ Δ : Set (Item α)} {A B : Formula α} :
      Δ ⊆ Γ → StrongSet Δ → Deriv S true (insert (⊹A) Δ) (⊹B) →
      Deriv S st Γ (Item.cmp A B)
  /-- (+▵≥I.), p. 294. -/
  | geqI {st : Bool} {Γ : Set (Item α)} {A B : Formula α}
      (h : st = false ∨ S.geqIStar = true) :
      Deriv S st Γ (Item.cmp B A) → Deriv S st Γ (⊹(A ⊵ B))
  /-- (+▵≥E.), p. 294. -/
  | geqE {Γ : Set (Item α)} {A B : Formula α} :
      Deriv S false Γ (⊹(A ⊵ B)) → Deriv S false Γ (Item.cmp B A)

/-- Derivability in the calculus `S`. -/
scoped notation:50 Γ:51 " ⊢[" S "] " c:51 => Deriv S false Γ c

namespace Deriv

variable {S : System} {st : Bool} {Γ Γ' Δ : Set (Item α)} {A B : Formula α} {c : Concl α}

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
  | modContr _ _ ih₁ ih₂ => exact modContr (ih₁ hΓ) (ih₂ hΓ)
  | sa3 _ ih => exact sa3 (ih hΓ)
  | sa3s _ hΔ hs d ih _ => exact sa3s (ih hΓ) (hΔ.trans hΓ) hs d
  | sa3sBot _ hΔ hs d ih _ => exact sa3sBot (ih hΓ) (hΔ.trans hΓ) hs d
  | sa4 _ ih => exact sa4 (ih hΓ)
  | sa4s _ hΔ hs d ih _ => exact sa4s (ih hΓ) (hΔ.trans hΓ) hs d
  | sa4sBot _ hΔ hs d ih _ => exact sa4sBot (ih hΓ) (hΔ.trans hΓ) hs d
  | posProbI _ ih => exact posProbI (ih hΓ)
  | posProbE _ ih => exact posProbE (ih hΓ)
  | massProbI _ ih => exact massProbI (ih hΓ)
  | massProbE _ ih => exact massProbE (ih hΓ)
  | wassProbI _ ih => exact wassProbI (ih hΓ)
  | wassProbE _ ih => exact wassProbE (ih hΓ)
  | massDiaI _ ih => exact massDiaI (ih hΓ)
  | massDiaE _ ih => exact massDiaE (ih hΓ)
  | massNegI _ ih => exact massNegI (ih hΓ)
  | massNegE _ ih => exact massNegE (ih hΓ)
  | mrejNegI _ ih => exact mrejNegI (ih hΓ)
  | mrejNegE _ ih => exact mrejNegE (ih hΓ)
  | cmpMpPos _ _ ih₁ ih₂ => exact cmpMpPos (ih₁ hΓ) (ih₂ hΓ)
  | cmpMpMass _ _ ih₁ ih₂ => exact cmpMpMass (ih₁ hΓ) (ih₂ hΓ)
  | cmpMpWass _ _ ih₁ ih₂ => exact cmpMpWass (ih₁ hΓ) (ih₂ hΓ)
  | cmpCp hΔ hs d _ => exact cmpCp (hΔ.trans hΓ) hs d
  | geqI h _ ih => exact geqI h (ih hΓ)
  | geqE _ ih => exact geqE (ih hΓ)

/-- Weakening by one premiss. -/
theorem weaken_insert (h : Deriv S st Γ c) (φ : Item α) : Deriv S st (insert φ Γ) c :=
  h.weaken (Set.subset_insert φ Γ)

/-- The first premiss of a context is derivable. -/
theorem hyp (φ : Item α) (Γ : Set (Item α)) : Deriv S st (insert φ Γ) φ :=
  ax (Set.mem_insert φ Γ)

end Deriv

end Multilateral.PEML
