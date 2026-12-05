# Lean 4 formalization of “The Trolley Retrieval Problem”

A Lean 4 formalization, with Mathlib, of the paper “The Trolley Retrieval Problem” by Pedro M. Q. Cruz, whose text is
in [`paper/the-trolley-retrieval-problem.pdf`](paper/the-trolley-retrieval-problem.pdf). The documentation of each
formalized item quotes the paper verbatim.

## The problem and the results

Bob moves an invisible trolley along a semi-infinite track whose cells are labelled by a permutation c of the positive
integers. After each move he learns only whether the label of the trolley's cell is below the current time step, and
to retrieve the trolley he must identify its current position. The results fall into three families.

- **The Dichotomy Theorem:** he can do so if and only if c has no identity tail, that is, if c(n) ≠ n for infinitely
  many n, and he then wins with a single walk fixed in advance, along a chain of jump records of c.
- **The price of fixing the moves:** retrieval can be exponentially slower than with adaptive moves and, on suitable
  permutations, slower than any prescribed function of the adaptive retrieval time.
- **Computing Bob's moves:** a single algorithm following a chain of jump records wins given one number about c, but
  not from its labels alone, whereas one adapting its moves once can win from the labels alone.

In Lean, the Dichotomy Theorem is `TrolleyRetrieval.dichotomy_theorem`. Table 1 of the paper, `FIDELITY.md` and the
`alignment` block of `formalization.yaml` list every formalized item with its Lean counterpart, in the namespace
`TrolleyRetrieval`.

## What is formalized

Every numbered definition, lemma, proposition, theorem and corollary of the paper is formalized, and so are Remark 4,
equations (1) and (2), the Dichotomy Theorem, the problem it answers (Section 1, boxed), and the definitions from the
paper that the statements use, such as the identity tail. Counting Lemma 9 and Theorems 13 and 18 once per part, the
formalization covers 36 items: 22 statements, 13 definitions and the problem, all listed in Table 1 of the paper, and
each of the 22 statements is proved. The problem, being a question, has no Lean declaration of its own: the
formalization quotes it in its documentation and expresses it through the setup of Section 2 and the game model of
Definition 2.

The Challenge also states and proves one technical lemma, `swapLabels_involutive`, which makes c_P a permutation and
has no counterpart in the paper: `swapPerm`, the Lean counterpart of c_P, is built from it. `comparator.json` lists it
with the compared theorems, so that Comparator compares its statement, as for the 22 statements.

In the formalization, cells and starts are positive integers, and c is a permutation of them. A strategy is, as in
Definition 2, a function on finite report histories, and a randomized strategy is a probability measure on
deterministic ones. Kuhn's theorem, which Remark 4 cites to pass from behavioural strategies to such measures, is not
formalized. Appendix A of the paper also says how the formalization encodes the notions of computation of Section 8
and the values of notions that the paper defines only in some cases, and which six Lean statements say slightly more
than the paper.

The rest of the paper, including the written proofs of the formalized results, is not machine-checked, although the
Lean proofs of the 22 statements follow the written ones. Example 11 is not formalized: like the figures, it was added
to illustrate the arguments and to help the reader build intuition.

## Layout

The formalization is submitted to the Palomar registry, a registry of machine-checked proofs in Lean 4, and has the
layout that Palomar requires: a Challenge states the results, a Solution proves them, and Comparator checks that the
two agree.

- `TrolleyRetrieval/Challenge.lean`, **the Challenge**: the 22 statements and the definitions they use, in one file
  that imports only Mathlib and states them without proof (`sorry`). The documentation of each of the 36 items quotes
  the paper verbatim and explains how the Lean expresses it. The Challenge states every formalized statement of the
  paper, not only the main results, so that Comparator checks each of them; this makes it longer than a Challenge
  stating the main results alone.
- `TrolleyRetrieval/Solution.lean`, **the Solution**: the development modules declare the compared theorems, under
  their Challenge names and with the Challenge's statements, and prove them; the Solution gathers them for Comparator.
- `TrolleyRetrieval/Definitions.lean`: a byte-identical copy of every definition of the Challenge, and of the one lemma
  they use, in the Challenge's order. The Challenge may import only Mathlib, so the development imports this module
  instead.
- The development: one module for each of Sections 2 to 7 of the paper, and three for Section 8, one for each part of
  its text. Each module's documentation says what it proves. The discussion, Section 9, is not formalized.

  | Module | Section of the paper |
  |---|---|
  | `TrolleyRetrieval/Model.lean` | 2, Setup |
  | `TrolleyRetrieval/Losing.lean` | 3, The losing condition |
  | `TrolleyRetrieval/Framework.lean` | 4, The framework of the winning direction |
  | `TrolleyRetrieval/JumpRecords.lean` | 5, Jump records |
  | `TrolleyRetrieval/RecordWalk.lean` | 6, Record chains and the record walk |
  | `TrolleyRetrieval/Speed.lean` | 7, The price of fixing the moves |
  | `TrolleyRetrieval/Computing.lean` | 8, Computing Bob's moves: Definition 16 and Lemma 17 |
  | `TrolleyRetrieval/ChoosingRecords.lean` | 8, Computing Bob's moves: Theorem 18 and Proposition 19 |
  | `TrolleyRetrieval/AdaptingOnce.lean` | 8, Computing Bob's moves: Theorem 20 |

- `TrolleyRetrieval.lean`: the library root, which imports the development and the Solution, never the Challenge,
  which repeats the development's definitions under the same names.
- `comparator.json`: what Comparator compares: the Challenge and Solution modules, the 22 statements and the technical
  lemma described above, in the order of the paper, and the three permitted axioms.
- `formalization.yaml`: the metadata, in version 0.4 of the
  [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) format: the source, the
  classification, the scope, the main results, how the work was produced and reviewed, each item's Lean counterpart
  and fidelity tag (its `alignment` block), and the encoded and stronger items (its `fidelity` block).
- `FIDELITY.md`: the fidelity record (below).
- `LICENSE`: the Apache License 2.0.
- `paper/the-trolley-retrieval-problem.pdf`: the paper.
- `lakefile.toml`, `lean-toolchain` and `lake-manifest.json`: the Lake project, with Lean and Mathlib `v4.35.0`.

## The fidelity record

`FIDELITY.md` says how each Lean statement, definition and proof matches the paper, and sets each written
proof, step by step, beside the Lean's. Each of the 36 items carries one of three tags, as in Table 1 of the paper:
*as stated*, the Lean says what the paper says; *encoded*, it says the same in every case that the paper considers,
through an encoding that its documentation explains; *stronger*, it says more than the paper.

## Building and checking

The toolchain is Lean `v4.35.0`, which [elan](https://github.com/leanprover/elan) installs from `lean-toolchain`,
with Mathlib `v4.35.0`, pinned in `lake-manifest.json`. From the root of the repository:

```sh
lake exe cache get                              # Mathlib's prebuilt files
lake build                                      # the development and the Solution
lake build TrolleyRetrieval.Challenge           # the Challenge
lake env lean TrolleyRetrieval/Challenge.lean   # the Challenge alone, as Palomar compiles it
lake comparator                                 # the Solution against the Challenge, as comparator.json says
```

`lake build` completes with no error, no warning and no `sorry`. `lake build TrolleyRetrieval.Challenge` and
`lake env lean TrolleyRetrieval/Challenge.lean` complete with no error, and their only warnings are
`` declaration uses `sorry` ``, one for each of the 22 statements.
`lake comparator` reads `comparator.json` and ends with “Your solution is okay!”; it builds the project inside a
`bwrap` sandbox, so it needs bubblewrap (see `lake help comparator`).

Comparator verifies that the proved statements are exactly those of the Challenge, that every definition they reach is
identical to the Challenge's, and that the proofs use only the three standard axioms `propext`, `Classical.choice` and
`Quot.sound`. Lean's kernel then re-checks every proof on which the statements depend. A reader therefore needs to
check only that the Challenge's definitions and statements say what the paper says.

## How the work was produced

The formalization is an autoformalization directed by the author, in which the Lean follows the paper's statements and
written proofs: Claude Opus 5.5 wrote the Lean and assisted in directing; GPT-6.1 Sol, from another model family,
reviewed the statements and every round of proofs, translated them back into English without seeing the paper, and
audited the paper's prose for unsupported mathematical claims; GPT-6.1 Sol and Claude Fable 5.2 also reviewed the
paper's mathematics by reading only the paper; and the author signed off every statement against the paper before its
proof, and every round of proofs. Appendix B of the paper, in `paper/`, describes how the results were found and
formalized in interaction with AI agents, and `formalization.yaml` records the agents and the review in its
`automation` and `review` blocks.

## Licence

Released under the Apache License 2.0; see `LICENSE`.
