/-
Moral vocabulary (Chapter 5): conservativeness over EML.

The rules for moral vocabulary add nothing to the logic of sentences that do not contain
`wrong` or `right`: a signed sentence of EML follows from signed sentences of EML with the
moral rules just in case it follows without them.
-/
import Multilateral.Moral.Calculus

namespace Multilateral.Moral

open Multilateral.EML
open Multilateral.EML.Formula
open Multilateral.Expressive

universe u

variable {α β : Type u}

/-- A sentence of EML over the descriptive atoms, as a sentence of the moral language. -/
def desc : Formula α → Formula (Atom α β)
  | .atom p => .atom (.desc p)
  | .neg A => .neg (desc A)
  | .and A B => .and (desc A) (desc B)
  | .dia A => .dia (desc A)

/-- A signed sentence of EML as an item of the moral calculus. -/
def descItem (φ : SFormula α) : MItem α β := .sf ⟨φ.sign, desc φ.formula⟩

private theorem uEval_desc {ι : Type u} (V : ι → Valuation (Atom α β)) (A : Formula α)
    (x : ι) : (desc A : Formula (Atom α β)).uEval V x ↔ A.uEval (fun y p => V y (.desc p)) x := by
  induction A generalizing x with
  | atom p => exact Iff.rfl
  | neg A ih => exact not_congr (ih x)
  | and A B ihA ihB => exact and_congr (ihA x) (ihB x)
  | dia A ih => exact exists_congr fun y => ih y

private theorem msat_descItem {ι : Type u} (V : ι → Valuation (Atom α β)) (φ : SFormula α) :
    MSat V (.item (descItem φ)) ↔ USat (fun y p => V y (.desc p)) (EML.Concl.sf φ) := by
  obtain ⟨s, A⟩ := φ
  cases s with
  | pos => exact forall_congr' fun x => uEval_desc V A x
  | neg => exact forall_congr' fun x => not_congr (uEval_desc V A x)
  | wrej => exact exists_congr fun x => not_congr (uEval_desc V A x)
  | wass => exact exists_congr fun x => uEval_desc V A x

/-- The moral model in which the descriptive atoms are as in `V` and no act is wrong or
right. -/
private def extend {ι : Type u} (V : ι → Valuation α) : ι → Valuation (Atom α β)
  | x, .desc p => V x p
  | _, .wrong _ => False
  | _, .right _ => False

/-- **Conservativeness**: the moral rules prove no new inferences among signed sentences
of EML. -/
theorem conservative {Δ : Set (SFormula α)} {φ : SFormula α} :
    ((descItem '' Δ : Set (MItem α β)) ⊢ᵐ descItem φ) ↔ Δ ⊢ᵉ EML.Concl.sf φ := by
  constructor
  · intro h
    refine EML.Deriv.raa ?_
    by_contra hc
    obtain ⟨ι, hne, V, hV⟩ := EML.model_existence_universal hc
    have hs := soundness h (extend (β := β) V) (fun _ _ h => h.1) (by
      rintro _ ⟨ψ, hψ, rfl⟩
      exact (msat_descItem _ ψ).2 (hV ψ (Or.inr hψ)))
    exact EML.usat_contra ((msat_descItem _ φ).1 hs) (hV _ (Or.inl rfl))
  · intro h
    refine completeness fun ι hne V _ hΓ => (msat_descItem V φ).2 ?_
    have := hne
    exact EML.soundness_universal h _ fun ψ hψ => (msat_descItem V ψ).1 (hΓ _ ⟨ψ, hψ, rfl⟩)

end Multilateral.Moral
