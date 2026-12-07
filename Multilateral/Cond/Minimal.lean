/-
A self-contained check that the rules for conditionals of Chapter 8, as stated, yield
absurdity from no premisses.

Source: *Reasoning with Attitude*, pp. 238 and 245, with the base rules of pp. 90 and 121.

This file uses core Lean only: no Mathlib and nothing from the rest of the formalization.
The calculus below has exactly the seven rules the derivation uses. Conditional proof
appears only in its weakest form, with no side premisses: the subderivation may use the
discharged assumption and nothing else. So the result does not depend on how the side
conditions of the conditional proof rules are read.
-/

namespace Multilateral.Cond.Minimal

/-- Sentences: atoms, negation, conjunction and the conditional. -/
inductive Sentence : Type
  | atom : Nat → Sentence
  | neg : Sentence → Sentence
  | and : Sentence → Sentence → Sentence
  | cond : Sentence → Sentence → Sentence

/-- Attitude expressions: `+A`, `−A`, `⇒₊(A, B)`, `⇒₋(A, B)`, and absurdity. -/
inductive Att : Type
  | pos : Sentence → Att
  | neg : Sentence → Att
  | cpos : Sentence → Sentence → Att
  | cneg : Sentence → Sentence → Att
  | bot : Att

/-- Derivability from a list of assumptions. -/
inductive Derives : List Att → Att → Prop
  /-- An assumption may be used. -/
  | hyp {Γ : List Att} {φ : Att} : φ ∈ Γ → Derives Γ φ
  /-- (+∧E.₁), p. 90. -/
  | andE1 {Γ : List Att} {A B : Sentence} : Derives Γ (.pos (.and A B)) → Derives Γ (.pos A)
  /-- (+∧E.₂), p. 90. -/
  | andE2 {Γ : List Att} {A B : Sentence} : Derives Γ (.pos (.and A B)) → Derives Γ (.pos B)
  /-- (+¬E.), p. 90. -/
  | posNegE {Γ : List Att} {A : Sentence} : Derives Γ (.pos (.neg A)) → Derives Γ (.neg A)
  /-- (⇒₊CP), p. 245, with no side premisses. -/
  | cpPos {Γ : List Att} {A B : Sentence} : Derives [.pos A] (.pos B) → Derives Γ (.cpos A B)
  /-- (⇒₋CP), p. 245, with no side premisses. -/
  | cpNeg {Γ : List Att} {A B : Sentence} : Derives [.pos A] (.neg B) → Derives Γ (.cneg A B)
  /-- (+→I.), p. 238. -/
  | condIPos {Γ : List Att} {A B : Sentence} :
      Derives Γ (.cpos A B) → Derives Γ (.pos (.cond A B))
  /-- (−→I.), p. 238. -/
  | condINeg {Γ : List Att} {A B : Sentence} :
      Derives Γ (.cneg A B) → Derives Γ (.neg (.cond A B))
  /-- (Strong Rejection), p. 90. -/
  | strongRej {Γ : List Att} {A : Sentence} :
      Derives Γ (.pos A) → Derives Γ (.neg A) → Derives Γ .bot

open Derives in
/-- Absurdity from no premisses: `(p ∧ ¬p) → p` is both strongly asserted and strongly
rejected. -/
theorem absurdity (p : Sentence) : Derives [] .bot :=
  strongRej
    (condIPos (cpPos (andE1 (hyp (List.mem_singleton.mpr rfl)))))
    (condINeg (cpNeg (posNegE (andE2 (B := .neg p) (hyp (List.mem_singleton.mpr rfl))))))

end Multilateral.Cond.Minimal
