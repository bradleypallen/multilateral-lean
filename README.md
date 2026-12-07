# A Lean 4 formalization of Basic and Epistemic Multilateral Logic

Dec 7, 2026 · Bradley P. Allen

## Summary

The metatheory of Chapters 3 and 4 of Incurvati and Schlöder's *Reasoning with Attitude* (OUP 2023) is now machine-checked in Lean 4. The soundness, completeness and classicality theorems for Basic Multilateral Logic (BML) and Epistemic Multilateral Logic (EML) all hold, and so does every derived rule in Figures 3.2–3.4 and 4.4–4.7.

The formalization is about 3,000 lines and 227 theorems, on Lean 4.34 with Mathlib. It has no unproved steps and uses no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`).

The book's results stand. Several of its proofs had gaps or were replaced by different arguments, and a number of statements and rule labels are misprinted.

## What is proved

| Result | In the book | Lean name | Notes |
| --- | --- | --- | --- |
| The logic of assertion in BML is classical | Theorem 3.6.1 | `BML.classicality` | Holds for any number of atoms |
| BML soundness for ω-pointed models | Theorem 3.8.2 | `BML.soundness` |  |
| BML completeness | Theorem 3.8.3 | `BML.completeness` | Countably many atoms, as the book stipulates (p. 66) |
| BML derived rules | Figures 3.1–3.4, pp. 83–85, 93 | `BML.Deriv.*` | Stars exactly as printed |
| Failure of reductio, proof by cases and conditional proof in BML | p. 85 | `BML.*_metarule_fails` | Explicit counterexamples |
| EML soundness for S5 under τ | Theorem 4.9.1 | `EML.soundness` |  |
| EML completeness | Theorem 4.9.5 | `EML.completeness` | No assumption on the number of atoms |
| EML model existence | Theorem 4.9.6 | `EML.model_existence` |  |
| EML extends S5 | Theorem 4.6.1 | `EML.s5_embedding` | Corollary of completeness |
| EML derived rules | Figures 4.4–4.7, pp. 111–115 | `EML.Deriv.*` | Restrictions exactly as printed |
| No modal collapse: +◇p ⊬ +p | p. 122 | `EML.no_modal_collapse` |  |
| Yalcinean sentences are absurd: +(A ∧ ◇¬A) ⊢ ⊥ | p. 127 | `EML.Deriv.absurd_of_yalcinean` |  |

All names sit under the namespace `Multilateral`.

## Where the proofs differ from the book

Three of the main proofs take a different route from the book's.

- **BML completeness.** The book derives Lemma 3.8.4 from Theorem 3.6.1 and the completeness of classical logic. The formalization builds maximal consistent sets of strongly signed sentences directly, and Theorem 3.6.1 then follows from model existence.
- **EML soundness.** The book rewrites each starred subderivation over fresh atoms (Definition 4.9.3, Lemma 4.9.4). The formalization uses *weak models*, which interpret ◇A by any global proposition that holds whenever A is true somewhere. Derivations without ◇-eliminations are sound for weak models, and a weak model can be collapsed onto one point, which is what Smileian reductio\* needs.
- **EML completeness.** The given set is first extended to a maximal consistent set, which settles every ◇A. The canonical model is then universal, so no accessibility relation has to be shown to be an equivalence. Theorem 4.6.1 is not assumed; it is derived afterwards.

## Results not in the book

Four results came out of the formalization that the book does not state.

- **Cut is admissible in both calculi** (`BML.Deriv.cut`, `EML.Deriv.cut`). In BML this needs an induction over derivations, because a derivation that uses a weakly rejected premiss cannot be plugged into a starred subderivation. In EML it is immediate, since every force marker has a contradictory.
- **BML completeness fails for uncountably many atoms** (`BML.completeness_fails_of_uncountable`). There is a consistent set with no ω-pointed model, so the book's countability stipulation cannot be dropped.
- **The printed restrictions are necessary.** Without their stars, (⊖¬E.), (⊖∨I.) and (⊖⊃E.₁) of Figure 3.4 and (SA₁\*) and (SA₂\*) of Figure 4.4 are unsound.
- **Eight derived EML rules cannot be derived without a ◇-elimination** (`EML.*_needs_diaE`): (+□I.), (−□E.), (⊕□I.), (⊖□E.), (−◇I.), (⊖◇I.), (+◇¬E.) and (−¬◇E.). The book asserts this for (+□I.) on p. 122. Every other derived rule is free of ◇-eliminations and may be used inside a starred subderivation.

## Gaps and misprints in Chapters 3 and 4

None of these affects a numbered theorem or a rule in the figures. Two are gaps in proofs; the rest are wording or labels.

**Gaps in proofs**

- **Chaining derived rules (pp. 91–92).** The soundness proof (p. 94) reads the star as “no ⊖ premisses anywhere in the subderivation”. On that reading the displayed derivations of (+∨I.), (+⊃E.) and the major premiss of (+∨E.) cover only premisses that were themselves obtained without ⊖. The unrestricted rules of Figure 3.2 need cut, which the book does not state.
- **Model existence for BML (p. 95).** The enumeration of ⊖-premisses gives no model when there are none. Lemma 3.8.5 draws a conclusion about strongly rejected premisses from Lemma 3.8.4, which covers only asserted ones. Lemma 3.8.4 applies Theorem 3.6.1 to ⊥, which that theorem does not mention.

**Statements to correct**

| Page | Printed | Correction |
| --- | --- | --- |
| 94–95 | Theorems 3.8.2 and 3.8.3 with ⊨ and ⊢ exchanged | Soundness is ⊢ to ⊨; completeness is ⊨ to ⊢ |
| 93 | The ∨-under-⊖ subderivations “can be unrestricted” | (⊖∨I.) needs its starred premisses, as Figure 3.4 shows |
| 94 | “asserted premisses” in the soundness proof | Asserted or strongly rejected premisses |
| 96 | V ⊨ Γ ∪ {−A} in the first completeness case | V ⊨ Γ ∪ {⊖A} |
| 86 | “it is consistent to assert a sentence just in case it is absurd to weakly reject it” | Asserting is absurd just in case one is committed to weakly rejecting; with no commitments both are consistent |
| 81 | Weak rejections can serve in an “evidence-preserving” proof theory | “commitment-preserving”, as the surrounding argument requires |
| 120 | “(+□E.) cannot be used in Smileian reductio\* proofs” | (+□I.); (+□E.) is derivable without ◇-eliminations |
| 121, 132 | Figure captions: starred subderivations use no “◇-Elimination rules” | Read as exactly (+◇E.) and (⊕◇E.), as p. 119 says; the derived (−◇E.) and (⊖◇E.) of Figure 4.6 are permitted |

**Rule labels to correct**

| Page | Where | Printed | Should read |
| --- | --- | --- | --- |
| 91 | Derivation of (+∨I.₁) | (SR₂) | (SR₂\*) |
| 91 | Derivation of (+∨E.) | (SR₁), twice | (SR₁\*) |
| 92 | Derivation of (−⊃I.) | (SR₂\*) | (SR₁\*) |
| 92 | Derivation of (⊖¬E.) | (SR₁\*) | (SR₂\*) |
| 93 | Derivation of (Reductio) | (−⊃E.) | (+⊃E.) |
| 112 | Rule displayed as (SA₁\*) | Called (SA₂) in the text | (SA₁\*) |
| 121 | Figure 4.3 | (+∧I.₁), (+∧I.₂) | (+∧E.₁), (+∧E.₂) |
| 132 | Derivation of (SA₁\*) | (SR₂\*)¹ and (SR₄)² | (SR₁\*)² and (SR₄)¹ |
| 133 | Figure 4.5 | (⊖∨I.₂) | (⊕∨I.₂) |
| 133 | Figure 4.7 | (−◇E.) | (−□E.) |

## Scope and caveats

- **Not yet reviewed.** The formalization and this note were produced by Claude in one working session. No person has yet compared the Lean definitions and theorem statements with the book.
- **The book's own proofs of Theorems 4.9.1, 4.9.5 and 4.9.6 are not checked.** The theorems are proved by other routes. Definition 4.9.3 and Lemma 4.9.4 are not formalized, and Theorem 4.9.2 is subsumed by 4.9.1.
- **Only formal content is machine-checked.** The corrections for pp. 81 and 86 are readings of the prose. The philosophical argument of both chapters is outside the formalization.
- **Encoding of the star.** A starred subderivation is a derivation from a subset of the premisses containing only + and − sentences. In EML it must also avoid (+◇E.) and (⊕◇E.). This is the reading the book's soundness proofs use.
- **Encoding of S5.** S5 consequence is local consequence over Kripke models whose accessibility relation is an equivalence. Derivations are sequent-style natural deduction over sets of premisses.
- **Chapters 7 to 9 are not formalized.** The truth predicate, conditionals and probability operators remain open.
- **Sources.** The Lean code is in this repository.

## Repository layout

```
Multilateral/BML/   Syntax, Calculus, DerivedRules, Semantics, Soundness,
                    Completeness, Classicality, Countability
Multilateral/EML/   Syntax, Calculus, Semantics, Soundness, Consequences,
                    Completeness, DerivedRules
logs/               build log and axiom audits
```

The `Audit*.lean` files print the axioms each main theorem depends on; their output is in `logs/`.

## Building

Requires [elan](https://github.com/leanprover/elan). The project uses Lean 4.34.0 and the matching Mathlib release.

```bash
lake exe cache get
lake build
```

## Licence

MIT; see [LICENSE](LICENSE).

## Reference

Luca Incurvati and Julian J. Schlöder, *Reasoning with Attitude: Foundations and Applications of Inferential Expressivism*, Oxford University Press, 2023. [doi:10.1093/oso/9780197620984.001.0001](https://doi.org/10.1093/oso/9780197620984.001.0001)
