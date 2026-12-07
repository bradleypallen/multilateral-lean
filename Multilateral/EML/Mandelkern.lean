/-
Epistemic Multilateral Logic (EML): Mandelkernian sentences are consistent.

Source: *Reasoning with Attitude*, §8.5, p. 260.
-/
import Multilateral.EML.Soundness

namespace Multilateral.EML

universe u

variable {α : Type u}

open Formula

/-- Mandelkernian sentences are not absurd in EML (p. 260): for distinct atoms `p` and
`q`, strongly asserting `(p ∧ ◇¬p) ∨ (q ∧ ◇¬q)` together with `◇(p ∧ ◇¬p)` is
consistent. -/
theorem mandelkern_consistent {p q : α} (hpq : q ≠ p) :
    Consistent {⊹((atom p ⋏ ◇∼(atom p)) ⋎ (atom q ⋏ ◇∼(atom q))),
      ⊹◇(atom p ⋏ ◇∼(atom p))} := by
  intro h
  -- Two points: `p` is true at one, and every other atom at the other.
  let V : Bool → Valuation α := fun b r => (r = p ∧ b = true) ∨ (r ≠ p ∧ b = false)
  have hp_t : (atom p).uEval V true := Or.inl ⟨rfl, rfl⟩
  have hp_f : ¬ (atom p).uEval V false := by
    rintro (⟨_, h⟩ | ⟨h, _⟩)
    · cases h
    · exact h rfl
  have hq_f : (atom q).uEval V false := Or.inr ⟨hpq, rfl⟩
  have hq_t : ¬ (atom q).uEval V true := by
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hpq h
    · cases h
  have hP : (atom p ⋏ ◇∼(atom p)).uEval V true := ⟨hp_t, false, hp_f⟩
  have hQ : (atom q ⋏ ◇∼(atom q)).uEval V false := ⟨hq_f, true, hq_t⟩
  refine soundness_universal h V ?_
  rintro ψ (rfl | rfl)
  · intro b
    show ¬ (¬ (atom p ⋏ ◇∼(atom p)).uEval V b ∧ ¬ (atom q ⋏ ◇∼(atom q)).uEval V b)
    cases b
    · exact fun hc => hc.2 hQ
    · exact fun hc => hc.1 hP
  · exact fun _ => ⟨true, hP⟩

end Multilateral.EML
