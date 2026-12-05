/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import TrolleyRetrieval.Losing
public import TrolleyRetrieval.Framework
public import TrolleyRetrieval.JumpRecords
public import TrolleyRetrieval.RecordWalk
public import TrolleyRetrieval.Speed
public import TrolleyRetrieval.Computing
public import TrolleyRetrieval.ChoosingRecords
public import TrolleyRetrieval.AdaptingOnce

/-!
# The Trolley Retrieval Problem: the Solution

The compared theorems are declared, under their Challenge names and with the Challenge's statements,
in the development modules imported above, which follow the order of the paper's sections; this
module only gathers them for `lake comparator`. Theorem 1 (`not_bobWins_of_hasIdentityTail`) and
Remark 4 (`randomized_strategies_lose`) are in `TrolleyRetrieval.Losing`; Proposition 5
(`clock_finiteness`) is in `TrolleyRetrieval.Framework`; Lemmas 6 and 7 (`jump_records`,
`reading_a_jump_record`) are in `TrolleyRetrieval.JumpRecords`; Lemma 9 (`recordWalk_records`,
`walkAlong_phases`, `walkAlong_times`, `walkAlong_displacement`), equation (2)
(`observation_split`), Theorem 10 (`walks_along_record_chains_win`) and the Dichotomy Theorem
(`dichotomy_theorem`) are in `TrolleyRetrieval.RecordWalk`. Lemma 12 (`neighbours_on_swaps`),
Theorem 13 (`fixed_walks_are_slow`, `hoverThenMarch_wins_fast`) and Corollaries 14 and 15
(`exponential_price`, `no_bound_on_the_price`) are in `TrolleyRetrieval.Speed`. Lemma 17
(`the_guess_can_be_computed`) is in `TrolleyRetrieval.Computing`, Theorem 18
(`no_rule_chooses_a_record_chain`, `no_algorithm_chooses_a_record_chain_from_programs`) and
Proposition 19 (`one_number_is_enough`) are in `TrolleyRetrieval.ChoosingRecords`, and Theorem 20
(`adapting_once_is_enough`) is in `TrolleyRetrieval.AdaptingOnce`. The definitions they use are the
Challenge's, copied byte for byte in `TrolleyRetrieval.Definitions`.
-/
