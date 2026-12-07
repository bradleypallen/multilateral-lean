/-
Probabilistic Epistemic Multilateral Logic (PEML): what is not derivable.

Source: *Reasoning with Attitude*, §9.6 (p. 288) and §9.8 (pp. 295–297).
-/
import Multilateral.PEML.Results

namespace Multilateral.PEML

universe u

variable {α : Type u}

open Formula Deriv

/-! ### Two small models -/

private theorem card_bool : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem cnt_true : cnt (fun b : Bool => b = true) = 1 := by
  have e : {b : Bool | b = true} = {true} := by
    ext b
    simp
  simp only [cnt, e, Set.ncard_singleton]

private theorem cnt_not_true : cnt (fun b : Bool => ¬ b = true) = 1 := by
  have h := cnt_add_cnt_not (fun b : Bool => b = true)
  rw [cnt_true, card_bool] at h
  omega

/-- Two points; every atom is true at one and false at the other. -/
private def twoV (α : Type u) : Bool → α → Prop := fun b _ => b = true

private def noExtra : Bool → Prop := fun _ => False

private theorem noExtra_ok : ∃ x, ¬ noExtra x := ⟨true, id⟩

/-! ### `▵` (p. 288) -/

/-- The second derivation of p. 288 is rightly blocked: `+¬▵p ⊬ −p`. -/
theorem neg_not_of_notProb (p : α) :
    ¬ ({⊹∼△(atom p)} : Set (Item α)) ⊢[strict] ⊟(atom p) := by
  intro h
  have hΓ : ∀ i ∈ ({⊹∼△(atom p)} : Set (Item α)), Sat (stdModel (twoV α) noExtra) i := by
    rintro i rfl
    intro x
    rw [ev_std]
    show ¬ Most fun y : Bool => y = true
    unfold Most
    rw [cnt_true, card_bool]
    omega
  exact soundness h rfl (twoV α) noExtra noExtra_ok hΓ true rfl

/-! ### The comparative (§9.8) -/

/-- **The Disjunctive Inference is not derivable** (pp. 295–296). From `A is at least as
probable as B` and `A is at least as probable as C` one cannot infer `A is at least as
probable as B or C`: take heads, tails and heads, with tails as not-heads. -/
theorem disjunctive_inference_fails (p : α) :
    ¬ ({⊹(atom p ⊵ ∼(atom p)), ⊹(atom p ⊵ atom p)} : Set (Item α)) ⊢[strict]
      ⊹(atom p ⊵ (∼(atom p) ⋎ atom p)) := by
  intro h
  have hΓ : ∀ i ∈ ({⊹(atom p ⊵ ∼(atom p)), ⊹(atom p ⊵ atom p)} : Set (Item α)),
      Sat (stdModel (twoV α) noExtra) i := by
    rintro i (rfl | rfl)
    · intro x
      rw [ev_std]
      refine Or.inl ?_
      show cnt (fun y : Bool => ¬ y = true) ≤ cnt (fun y : Bool => y = true)
      rw [cnt_true, cnt_not_true]
    · intro x
      rw [ev_std]
      exact Or.inl le_rfl
  have hc := (ev_std (twoV α) noExtra _ true).1
    (soundness h rfl (twoV α) noExtra noExtra_ok hΓ true)
  rcases hc with hc | hc
  · have hall : cnt (fun y => sev (twoV α) noExtra (∼(atom p) ⋎ atom p) y) = Nat.card Bool :=
      cnt_of_forall fun y => by
        show ¬ (¬ ¬ (y = true) ∧ ¬ (y = true))
        tauto
    have hone : cnt (fun y => sev (twoV α) noExtra (atom p) y) = 1 := cnt_true
    rw [hall, hone, card_bool] at hc
    omega
  · exact hc

/-- `A is at least as probable as B` does not entail `It might be that A` (p. 297). -/
theorem dia_not_of_geq (p q : α) :
    ¬ ({⊹(atom p ⊵ atom q)} : Set (Item α)) ⊢[strict] ⊹◇(atom p) := by
  intro h
  have he : ∃ x : PUnit.{1}, ¬ (fun _ => False) x := ⟨PUnit.unit, id⟩
  have hΓ : ∀ i ∈ ({⊹(atom p ⊵ atom q)} : Set (Item α)),
      Sat (stdModel (fun (_ : PUnit.{1}) (_ : α) => False) (fun _ => False)) i := by
    rintro i rfl
    intro x
    rw [ev_std]
    exact Or.inl (cnt_mono fun _ hy => False.elim hy)
  obtain ⟨_, hy⟩ := (ev_std _ _ _ PUnit.unit).1
    (soundness h rfl (fun (_ : PUnit.{1}) (_ : α) => False) (fun _ => False) he hΓ PUnit.unit)
  exact hy

/-! ### (+▵≥I.) must be kept out of starred subderivations

The book excludes only the elimination rule for the comparative from the coordination
principles* (p. 296). If the introduction rule may be used there, then strongly rejecting
`A is at least as probable as B` entails strongly rejecting `B ⊃ A`: a collapse of the
kind the book diagnoses for `▵` itself on p. 288. -/

/-- With (+▵≥I.) allowed in starred subderivations, `−(A ▵≥ B) ⊢ −(B ⊃ A)`. -/
theorem geq_collapse_lax (A B : Formula α) :
    ({⊟(A ⊵ B)} : Set (Item α)) ⊢[lax] ⊟(B ⇒ A) := by
  refine sr1s (Δ := {⊟(A ⊵ B)}) subset_rfl (StrongSet.singleton trivial) ?_
  -- Under the assumption `+(B ⊃ A)`, conditional proof for the comparative gives `≾(B, A)`.
  have hcmp : Deriv lax true (insert (⊹(B ⇒ A)) {⊟(A ⊵ B)}) (Item.cmp B A) := by
    refine cmpCp (Δ := {⊹(B ⇒ A)}) (by rintro x rfl; exact Or.inl rfl)
      (StrongSet.singleton trivial) ?_
    have hs : StrongSet ({⊹B, ⊹(B ⇒ A)} : Set (Item α)) := by
      rintro x (rfl | rfl) <;> trivial
    refine sr2s subset_rfl hs ?_
    have hI : Deriv lax true (insert (⊟A) {⊹B, ⊹(B ⇒ A)}) (⊹∼(B ⋏ ∼A)) :=
      ax (Or.inr (Or.inr rfl))
    exact strongRej (andI (ax (Or.inr (Or.inl rfl))) (posNegI (hyp _ _))) (posNegE hI)
  exact strongRej (geqI (Or.inr rfl) hcmp) (ax (Or.inr rfl))

/-- With (+▵≥I.) kept out of starred subderivations, that inference is not derivable. -/
theorem geq_no_collapse_strict (p : α) :
    ¬ ({⊟((atom p ⋏ ∼(atom p)) ⊵ atom p)} : Set (Item α)) ⊢[strict]
      ⊟(atom p ⇒ (atom p ⋏ ∼(atom p))) := by
  intro h
  have hΓ : ∀ i ∈ ({⊟((atom p ⋏ ∼(atom p)) ⊵ atom p)} : Set (Item α)),
      Sat (stdModel (twoV α) noExtra) i := by
    rintro i rfl
    intro x hx
    rcases (ev_std _ _ _ x).1 hx with hc | hc
    · have hone : cnt (fun y => sev (twoV α) noExtra (atom p) y) = 1 := cnt_true
      have hzero : cnt (fun y => sev (twoV α) noExtra (atom p ⋏ ∼(atom p)) y) = 0 :=
        cnt_eq_zero fun y hy => hy.2 hy.1
      rw [hone, hzero] at hc
      omega
    · exact hc
  refine soundness h rfl (twoV α) noExtra noExtra_ok hΓ false ?_
  rw [ev_std]
  show ¬ ((false = true) ∧ ¬ ((false = true) ∧ ¬ (false = true)))
  exact fun hc => Bool.false_ne_true hc.1

/-! ### "More probable than" cannot be established

The book defines `A is more probable than B` as `A is at least as probable as B, but B is
not at least as probable as A`, and says it is easy to see that `It must be that A`
entails `A is more probable than not A` (p. 296). The first conjunct is derivable
(`Deriv.geq_neg_of_box`). The second is not: the rules for the comparative are stated
only under strong assertion, so nothing allows one to strongly reject a comparative. -/

/-- From `It must be that A` one cannot derive that `not A` is not at least as probable
as `A`. -/
theorem not_geq_not_of_box (p : α) :
    ¬ ({⊹□(atom p)} : Set (Item α)) ⊢[strict] ⊹∼(∼(atom p) ⊵ atom p) := by
  intro h
  -- Every atom is true at both points, and comparatives get an extra chance to be true
  -- at one of them.
  have he : ∃ x : Bool, ¬ (fun b : Bool => b = true) x := ⟨false, Bool.false_ne_true⟩
  have hΓ : ∀ i ∈ ({⊹□(atom p)} : Set (Item α)),
      Sat (stdModel (fun (_ : Bool) (_ : α) => True) (fun b => b = true)) i := by
    rintro i rfl
    intro x
    rw [ev_std]
    show ¬ ∃ y : Bool, ¬ True
    exact fun ⟨_, hy⟩ => hy trivial
  have hc := (ev_std _ _ _ true).1
    (soundness h rfl (fun (_ : Bool) (_ : α) => True) (fun b => b = true) he hΓ true)
  exact hc (Or.inr rfl)

end Multilateral.PEML
