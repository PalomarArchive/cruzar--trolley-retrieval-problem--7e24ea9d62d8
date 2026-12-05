/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import TrolleyRetrieval.Definitions
public import TrolleyRetrieval.Model
public import TrolleyRetrieval.Losing
public import TrolleyRetrieval.Framework
public import TrolleyRetrieval.JumpRecords
public import TrolleyRetrieval.RecordWalk
public import TrolleyRetrieval.Speed
public import TrolleyRetrieval.Computing
public import TrolleyRetrieval.ChoosingRecords
public import TrolleyRetrieval.AdaptingOnce
public import TrolleyRetrieval.Solution

/-!
# The Trolley Retrieval Problem

The library root: the development and the Solution. The development is `Definitions`, the copies
of the Challenge's definitions, one module for each of Sections 2 to 7 of the paper (`Model`,
`Losing`, `Framework`, `JumpRecords`, `RecordWalk`, `Speed`), and three for Section 8, one for each
part of its text (`Computing`, `ChoosingRecords`, `AdaptingOnce`); the discussion, Section 9, is
not formalized. The root never imports `TrolleyRetrieval.Challenge`, which repeats the
development's definitions under the same names and states the compared theorems with `sorry`;
`lake build TrolleyRetrieval.Challenge` builds it.
-/
