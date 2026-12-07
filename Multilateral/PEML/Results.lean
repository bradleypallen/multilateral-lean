/-
Probabilistic Epistemic Multilateral Logic (PEML): results.

Source: *Reasoning with Attitude*, §9.4–9.6 and §9.8.
-/
import Multilateral.PEML.Soundness

namespace Multilateral.PEML

universe u

variable {α : Type u}

open Formula

namespace Deriv

variable {S : System} {st : Bool} {Γ Δ : Set (Item α)} {A B : Formula α} {c : Concl α}

/-! ### Basic derived rules of the EML part -/

/-- Cut into absurdity on a strongly rejected sentence. -/
theorem cut_bot_neg (h₁ : Deriv S st Γ (⊟A)) (h₂ : Deriv S st (insert (⊟A) Γ) .bot) :
    Deriv S st Γ .bot :=
  weakAss (sr4 h₂) h₁

/-- (SA₁) -/
theorem wass_of_pos (h : Deriv S st Γ (⊹A)) : Deriv S st Γ (⊕A) :=
  sr4 (strongRej (h.weaken_insert _) (hyp _ _))

/-- (⊕¬I.) -/
theorem wassNegI (h : Deriv S st Γ (⊖A)) : Deriv S st Γ (⊕∼A) :=
  sr4 (weakRej (negNegE (hyp _ _)) (h.weaken_insert _))

/-- (⊕¬E.) -/
theorem wassNegE (h : Deriv S st Γ (⊕∼A)) : Deriv S st Γ (⊖A) :=
  sr1 (weakAss (h.weaken_insert _) (negNegI (hyp _ _)))

/-- (⊖¬E.) -/
theorem wrejNegE (h : Deriv S st Γ (⊖∼A)) : Deriv S st Γ (⊕A) :=
  sr4 (weakRej (posNegI (hyp _ _)) (h.weaken_insert _))

/-- (+□E.) -/
theorem boxE (h : Deriv S st Γ (⊹□A)) : Deriv S st Γ (⊹A) := by
  have h' : Deriv S st (insert (⊖A) Γ) (⊟◇∼A) := posNegE (h.weaken_insert _)
  exact sr2 (strongRej (posDiaI (wassNegI (hyp _ _))) h')

/-- (+□I.) -/
theorem boxI (h : Γ ⊢[S] ⊹A) : Γ ⊢[S] ⊹□A := by
  have h' : insert (⊖∼◇∼A) Γ ⊢[S] ⊖A := wassNegE (wassDiaE (wrejNegE (hyp _ _)))
  have h'' : Γ ⊢[S] ⊹∼◇∼A := sr2 (weakRej (h.weaken_insert _) h')
  exact h''

/-- Cut on an asserted sentence, into an asserted conclusion. -/
theorem cut_pos (h₁ : Deriv S st Γ (⊹A)) (h₂ : Deriv S st (insert (⊹A) Γ) (⊹B)) :
    Deriv S st Γ (⊹B) := by
  refine sr2 (weakRej (h₁.weaken_insert _) (sr1 ?_))
  exact weakRej (h₂.weaken (Set.insert_subset_insert (Set.subset_insert _ _)))
    (ax (Or.inr (Or.inl rfl)))

/-- (+∨I.₁), in a form usable in starred subderivations. -/
theorem orI1 (h : Deriv S st Γ (⊹A)) : Deriv S st Γ (⊹(A ⋎ B)) := by
  have hn : Deriv S st (insert (⊹A) Γ) (⊟(∼A ⋏ ∼B)) :=
    sr1s (Δ := {⊹A}) (by rintro x rfl; exact Or.inl rfl) (StrongSet.singleton trivial)
      (strongRej (ax (Or.inr rfl)) (posNegE (andE1 (hyp _ _))))
  exact cut_pos h (posNegI hn)

/-- A hypothesis that is not strong may be replaced by one from which it follows. Starred
subderivations are untouched, because they cannot use such a hypothesis. -/
theorem subst_weak {φ ψ : Item α} (hφ : ¬ φ.Strong)
    (hrep : ∀ (st : Bool) (Γ : Set (Item α)), Deriv S st (insert ψ Γ) φ)
    (h : Deriv S st Γ c) : ∀ Γ₀, Γ ⊆ insert φ Γ₀ → Deriv S st (insert ψ Γ₀) c := by
  have strongSub : ∀ {Δ Γ Γ₀ : Set (Item α)}, Δ ⊆ Γ → StrongSet Δ → Γ ⊆ insert φ Γ₀ →
      Δ ⊆ insert ψ Γ₀ := by
    intro Δ Γ Γ₀ hΔ hs hΓ χ hχ
    rcases hΓ (hΔ hχ) with rfl | h
    · exact absurd (hs _ hχ) hφ
    · exact Or.inr h
  have push : ∀ {Γ Γ₀ : Set (Item α)} (χ : Item α), Γ ⊆ insert φ Γ₀ →
      insert χ Γ ⊆ insert φ (insert χ Γ₀) := by
    intro Γ Γ₀ χ hΓ x hx
    rcases hx with rfl | hx
    · exact Or.inr (Or.inl rfl)
    · rcases hΓ hx with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h)
  induction h with
  | ax hmem =>
    intro Γ₀ hΓ
    rcases hΓ hmem with rfl | h
    · exact hrep _ _
    · exact ax (Or.inr h)
  | strongRej _ _ ih₁ ih₂ => exact fun Γ₀ hΓ => strongRej (ih₁ Γ₀ hΓ) (ih₂ Γ₀ hΓ)
  | sr1s hΔ hs d _ => exact fun Γ₀ hΓ => sr1s (strongSub hΔ hs hΓ) hs d
  | sr2s hΔ hs d _ => exact fun Γ₀ hΓ => sr2s (strongSub hΔ hs hΓ) hs d
  | weakRej _ _ ih₁ ih₂ => exact fun Γ₀ hΓ => weakRej (ih₁ Γ₀ hΓ) (ih₂ Γ₀ hΓ)
  | sr1 _ ih =>
    intro Γ₀ hΓ
    refine sr1 ?_
    rw [Set.insert_comm]
    exact ih _ (push _ hΓ)
  | sr2 _ ih =>
    intro Γ₀ hΓ
    refine sr2 ?_
    rw [Set.insert_comm]
    exact ih _ (push _ hΓ)
  | weakAss _ _ ih₁ ih₂ => exact fun Γ₀ hΓ => weakAss (ih₁ Γ₀ hΓ) (ih₂ Γ₀ hΓ)
  | sr3 _ ih =>
    intro Γ₀ hΓ
    refine sr3 ?_
    rw [Set.insert_comm]
    exact ih _ (push _ hΓ)
  | sr4 _ ih =>
    intro Γ₀ hΓ
    refine sr4 ?_
    rw [Set.insert_comm]
    exact ih _ (push _ hΓ)
  | negNegI _ ih => exact fun Γ₀ hΓ => negNegI (ih Γ₀ hΓ)
  | negNegE _ ih => exact fun Γ₀ hΓ => negNegE (ih Γ₀ hΓ)
  | posNegI _ ih => exact fun Γ₀ hΓ => posNegI (ih Γ₀ hΓ)
  | posNegE _ ih => exact fun Γ₀ hΓ => posNegE (ih Γ₀ hΓ)
  | andI _ _ ih₁ ih₂ => exact fun Γ₀ hΓ => andI (ih₁ Γ₀ hΓ) (ih₂ Γ₀ hΓ)
  | andE1 _ ih => exact fun Γ₀ hΓ => andE1 (ih Γ₀ hΓ)
  | andE2 _ ih => exact fun Γ₀ hΓ => andE2 (ih Γ₀ hΓ)
  | posDiaI _ ih => exact fun Γ₀ hΓ => posDiaI (ih Γ₀ hΓ)
  | wassDiaI _ ih => exact fun Γ₀ hΓ => wassDiaI (ih Γ₀ hΓ)
  | posDiaE _ ih => exact fun Γ₀ hΓ => posDiaE (ih Γ₀ hΓ)
  | wassDiaE _ ih => exact fun Γ₀ hΓ => wassDiaE (ih Γ₀ hΓ)
  | modContr _ _ ih₁ ih₂ => exact fun Γ₀ hΓ => modContr (ih₁ Γ₀ hΓ) (ih₂ Γ₀ hΓ)
  | sa3 _ ih => exact fun Γ₀ hΓ => sa3 (ih Γ₀ hΓ)
  | sa3s _ hΔ hs d ih _ => exact fun Γ₀ hΓ => sa3s (ih Γ₀ hΓ) (strongSub hΔ hs hΓ) hs d
  | sa3sBot _ hΔ hs d ih _ =>
    exact fun Γ₀ hΓ => sa3sBot (ih Γ₀ hΓ) (strongSub hΔ hs hΓ) hs d
  | sa4 _ ih => exact fun Γ₀ hΓ => sa4 (ih Γ₀ hΓ)
  | sa4s _ hΔ hs d ih _ => exact fun Γ₀ hΓ => sa4s (ih Γ₀ hΓ) (strongSub hΔ hs hΓ) hs d
  | sa4sBot _ hΔ hs d ih _ =>
    exact fun Γ₀ hΓ => sa4sBot (ih Γ₀ hΓ) (strongSub hΔ hs hΓ) hs d
  | posProbI _ ih => exact fun Γ₀ hΓ => posProbI (ih Γ₀ hΓ)
  | posProbE _ ih => exact fun Γ₀ hΓ => posProbE (ih Γ₀ hΓ)
  | massProbI _ ih => exact fun Γ₀ hΓ => massProbI (ih Γ₀ hΓ)
  | massProbE _ ih => exact fun Γ₀ hΓ => massProbE (ih Γ₀ hΓ)
  | wassProbI _ ih => exact fun Γ₀ hΓ => wassProbI (ih Γ₀ hΓ)
  | wassProbE _ ih => exact fun Γ₀ hΓ => wassProbE (ih Γ₀ hΓ)
  | massDiaI _ ih => exact fun Γ₀ hΓ => massDiaI (ih Γ₀ hΓ)
  | massDiaE _ ih => exact fun Γ₀ hΓ => massDiaE (ih Γ₀ hΓ)
  | massNegI _ ih => exact fun Γ₀ hΓ => massNegI (ih Γ₀ hΓ)
  | massNegE _ ih => exact fun Γ₀ hΓ => massNegE (ih Γ₀ hΓ)
  | mrejNegI _ ih => exact fun Γ₀ hΓ => mrejNegI (ih Γ₀ hΓ)
  | mrejNegE _ ih => exact fun Γ₀ hΓ => mrejNegE (ih Γ₀ hΓ)
  | cmpMpPos _ _ ih₁ ih₂ => exact fun Γ₀ hΓ => cmpMpPos (ih₁ Γ₀ hΓ) (ih₂ Γ₀ hΓ)
  | cmpMpMass _ _ ih₁ ih₂ => exact fun Γ₀ hΓ => cmpMpMass (ih₁ Γ₀ hΓ) (ih₂ Γ₀ hΓ)
  | cmpMpWass _ _ ih₁ ih₂ => exact fun Γ₀ hΓ => cmpMpWass (ih₁ Γ₀ hΓ) (ih₂ Γ₀ hΓ)
  | cmpCp hΔ hs d _ => exact fun Γ₀ hΓ => cmpCp (strongSub hΔ hs hΓ) hs d
  | geqI h _ ih => exact fun Γ₀ hΓ => geqI h (ih Γ₀ hΓ)
  | geqE _ ih => exact fun Γ₀ hΓ => geqE (ih Γ₀ hΓ)

/-! ### Derived coordination principles (§9.4, pp. 282–283; p. 289) -/

/-- (SA₅): strong rejection implies moderate rejection. -/
theorem sa5 (h : Deriv S st Γ (⊟A)) : Deriv S st Γ (⊠A) := massNegE (sa3 (posNegI h))

/-- (SA₆): moderate rejection implies weak rejection. -/
theorem sa6 (h : Deriv S st Γ (⊠A)) : Deriv S st Γ (⊖A) := wassNegE (sa4 (massNegI h))

/-- (Moderate Rejection): strong assertion and moderate rejection are incompatible. -/
theorem moderateRejection (h₁ : Deriv S st Γ (⊹A)) (h₂ : Deriv S st Γ (⊠A)) :
    Deriv S st Γ .bot :=
  modContr (sa3 h₁) h₂

/-- (Moderate Assertion): moderate assertion and strong rejection are incompatible. -/
theorem moderateAssertion (h₁ : Deriv S st Γ (⊞A)) (h₂ : Deriv S st Γ (⊟A)) :
    Deriv S st Γ .bot :=
  modContr h₁ (sa5 h₂)

/-- (SR₃*), derivable as the book says (p. 289). The derivation in fact yields the
stronger `−A`. -/
theorem sr3Star (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (h : Deriv S true (insert (⊞A) Δ) .bot) :
    Deriv S st Γ (⊠A) :=
  sa5 (sr3 (sa4sBot (hyp _ _) (hΔ.trans (Set.subset_insert _ _)) hs h))

/-- (SR₄*), derivable as the book says (p. 289). -/
theorem sr4Star (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ) (h : Deriv S true (insert (⊠A) Δ) .bot) :
    Deriv S st Γ (⊞A) := by
  have h' : Deriv S true (insert (⊞∼A) Δ) .bot :=
    subst_weak (φ := ⊠A) (ψ := ⊞∼A) (fun h => h) (fun _ _ => massNegE (hyp _ _)) h Δ
      subset_rfl
  exact sa3 (sr2 (sa4sBot (wassNegI (hyp _ _)) (hΔ.trans (Set.subset_insert _ _)) hs h'))

/-- (SA₅*), p. 283. -/
theorem sa5Star (h : Deriv S st Γ (⊠A)) (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ)
    (hB : Deriv S true (insert (⊟A) Δ) (⊟B)) : Deriv S st Γ (⊠B) := by
  have sub : Deriv S true (insert (⊹∼A) Δ) (⊹∼B) := by
    refine posNegI (sr1s (Δ := insert (⊹∼A) Δ) subset_rfl (hs.insert trivial) ?_)
    have hnA : Deriv S true (insert (⊹B) (insert (⊹∼A) Δ)) (⊟A) :=
      posNegE (ax (Or.inr (Or.inl rfl)))
    refine cut_bot_neg hnA (strongRej (ax (Or.inr (Or.inl rfl))) (hB.weaken ?_))
    rintro x (rfl | hx)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr hx))
  exact massNegE (sa3s (massNegI h) hΔ hs sub)

/-- (SA₆*), p. 283. -/
theorem sa6Star (h : Deriv S st Γ (⊖A)) (hΔ : Δ ⊆ Γ) (hs : StrongSet Δ)
    (hB : Deriv S true (insert (⊠A) Δ) (⊠B)) : Deriv S st Γ (⊖B) := by
  have sub : Deriv S true (insert (⊞∼A) Δ) (⊞∼B) :=
    massNegI (subst_weak (φ := ⊠A) (ψ := ⊞∼A) (fun h => h)
      (fun _ _ => massNegE (hyp _ _)) hB Δ subset_rfl)
  exact wassNegE (sa4s (wassNegI h) hΔ hs sub)

/-! ### Principles about `probable` (p. 290) -/

/-- From `It must be that A` infer `It is probable that A`. -/
theorem prob_of_box (h : Γ ⊢[S] ⊹□A) : Γ ⊢[S] ⊹△A := posProbI (sa3 (boxE h))

/-- From `It is probable that A` infer `It might be that A`. -/
theorem dia_of_prob (h : Γ ⊢[S] ⊹△A) : Γ ⊢[S] ⊹◇A := posDiaI (sa4 (posProbE h))

/-- From `It is probable that A and B` infer `It is probable that A`. -/
theorem prob_and_left (h : Γ ⊢[S] ⊹△(A ⋏ B)) : Γ ⊢[S] ⊹△A :=
  posProbI (sa3s (Δ := ∅) (posProbE h) (Set.empty_subset _)
    (fun x hx => absurd hx (Set.notMem_empty x)) (andE1 (hyp _ _)))

/-- From `It is probable that A and B` infer `It is probable that B`. -/
theorem prob_and_right (h : Γ ⊢[S] ⊹△(A ⋏ B)) : Γ ⊢[S] ⊹△B :=
  posProbI (sa3s (Δ := ∅) (posProbE h) (Set.empty_subset _)
    (fun x hx => absurd hx (Set.notMem_empty x)) (andE2 (hyp _ _)))

/-- From `It is probable that A` infer `It is probable that A or B`. -/
theorem prob_or (h : Γ ⊢[S] ⊹△A) : Γ ⊢[S] ⊹△(A ⋎ B) :=
  posProbI (sa3s (Δ := ∅) (posProbE h) (Set.empty_subset _)
    (fun x hx => absurd hx (Set.notMem_empty x)) (orI1 (hyp _ _)))

/-- The first derivation of p. 288: from `+¬◇A` infer `−A`. No `◇`-elimination or `▵`
rule is used inside Smileian reductio*. -/
theorem neg_of_notDia : ({⊹∼◇A} : Set (Item α)) ⊢[S] ⊟A :=
  sr1s (Δ := {⊹∼◇A}) subset_rfl (StrongSet.singleton trivial)
    (strongRej (posDiaI (wass_of_pos (hyp _ _))) (posNegE (ax (Or.inr rfl))))

/-! ### Comparative probability (§9.8) -/

/-- Lassiter's inference (p. 295): from `It must be that B` and `A is at least as probable
as B` infer `It must be that A`. -/
theorem must_of_geq : ({⊹□B, ⊹(A ⊵ B)} : Set (Item α)) ⊢[S] ⊹□A :=
  boxI (cmpMpPos (boxE (ax (Or.inl rfl))) (geqE (ax (Or.inr rfl))))

/-- Inference (32), p. 295: from `Probably A` and `B is at least as probable as A` infer
`Probably B`. -/
theorem probably_of_geq : ({⊞A, ⊹(B ⊵ A)} : Set (Item α)) ⊢[S] ⊞B :=
  cmpMpMass (ax (Or.inl rfl)) (geqE (ax (Or.inr rfl)))

/-- From `A is at least as probable as B` and `It might be that B` infer `It might be that
A` (p. 297). -/
theorem dia_of_geq : ({⊹(A ⊵ B), ⊹◇B} : Set (Item α)) ⊢[S] ⊹◇A :=
  posDiaI (cmpMpWass (posDiaE (ax (Or.inr rfl))) (geqE (ax (Or.inl rfl))))

/-- Half of inference (35), p. 296: from `It must be that A` infer `A is at least as
probable as not A`. -/
theorem geq_neg_of_box : ({⊹□A} : Set (Item α)) ⊢[S] ⊹(A ⊵ ∼A) :=
  geqI (Or.inl rfl) (cmpCp (Δ := {⊹□A}) subset_rfl (StrongSet.singleton trivial)
    (boxE (ax (Or.inr rfl))))

end Deriv

end Multilateral.PEML
