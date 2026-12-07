/-
Basic Multilateral Logic (BML): completeness with respect to ω-pointed models needs a
countable language.

The book stipulates a countable set of atoms (§3.2, p. 66), so its Theorem 3.8.3 is
correctly stated. The results here are not in the book: they show that the stipulation
cannot be dropped. With uncountably many atoms there is a consistent set with no
ω-pointed model.
-/
import Multilateral.BML.Completeness

namespace Multilateral.BML

universe u

variable {α : Type u}

open Formula PointedModel

/-- Weakly reject every atom, and assert of any two distinct atoms that one of them holds.
Each point of a model can then falsify at most one atom, while every atom must be falsified
somewhere. -/
def pairwiseCover (α : Type u) : Set (SFormula α) :=
  {φ | (∃ p, φ = ⊖(atom p)) ∨ ∃ p q, p ≠ q ∧ φ = ⊹(atom p ⋎ atom q)}

/-- `pairwiseCover α` is always consistent: each finite part of it has an ω-pointed model. -/
theorem consistent_pairwiseCover (α : Type u) : Consistent (pairwiseCover α) := by
  intro hbot
  obtain ⟨Δ, hΔ, hfin, d⟩ := hbot.finite_support
  -- The finitely many atoms whose weak rejection is used.
  let F : Set α := (fun p => ⊖(atom p)) ⁻¹' Δ
  have hF : F.Finite := hfin.preimage (Set.injOn_of_injective fun p q h => by simpa using h)
  have : Countable F := hF.countable.to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat F
  -- At point `e p` exactly the atom `p` is false.
  let V : PointedModel α := fun n p => ∀ h : p ∈ F, e ⟨p, h⟩ ≠ n
  refine soundness d V ?_
  intro ψ hψ
  rcases hΔ hψ with ⟨p, rfl⟩ | ⟨p, q, hpq, rfl⟩
  · exact ⟨e ⟨p, hψ⟩, fun h => h hψ rfl⟩
  · intro n
    rw [eval_or]
    by_contra hc
    simp only [eval_atom, V, not_or, not_forall, not_not] at hc
    obtain ⟨⟨hp, hpn⟩, ⟨hq, hqn⟩⟩ := hc
    exact hpq (congrArg Subtype.val (he (hpn.trans hqn.symm)))

/-- An ω-pointed model of `pairwiseCover α` injects the atoms into `ω`. -/
theorem countable_of_models_pairwiseCover {V : PointedModel α}
    (hV : V.Models (pairwiseCover α)) : Countable α := by
  have key : ∀ p, ∃ x, ¬ V x p := fun p => hV (⊖(atom p)) (Or.inl ⟨p, rfl⟩)
  choose g hg using key
  have hinj : Function.Injective g := by
    intro p q hpq
    by_contra hne
    have h := hV (⊹(atom p ⋎ atom q)) (Or.inr ⟨p, q, hne, rfl⟩) (g p)
    rw [eval_or] at h
    rcases h with h | h
    · exact hg p h
    · exact hg q (hpq ▸ h)
  exact hinj.countable

/-- Over uncountably many atoms, model existence and hence completeness (Theorem 3.8.3)
fail for ω-pointed models: absurdity follows semantically from a consistent set. -/
theorem completeness_fails_of_uncountable [Uncountable α] :
    ∃ Γ : Set (SFormula α), Γ ⊨ᵇ .bot ∧ ¬ Γ ⊢ᵇ .bot :=
  ⟨pairwiseCover α,
    fun _ hV => not_countable (α := α) (countable_of_models_pairwiseCover hV),
    consistent_pairwiseCover α⟩

end Multilateral.BML
