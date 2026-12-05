/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib

/-!
# The Trolley Retrieval Problem: the definitions

A byte-identical copy of every definition of `TrolleyRetrieval/Challenge.lean`, and of the lemmas
those definitions use, in the Challenge's order. The Challenge may import only Mathlib, so the
development imports this module instead, and `lake comparator` checks that the elaborated
declarations agree.
-/

@[expose] public section

namespace TrolleyRetrieval

open Classical in
/-- **Section 2, the formal setup**

> Formally, cells are indexed by $\mathbb{N}^+=\{1,2,3,\dots\}$ on a half-infinite line, cell $0$
> is the cliff, and cell $n$ carries the label $c(n)$ of a fixed permutation $c\colon
> \mathbb{N}^+\to \mathbb{N}^+$. When Bob chooses the directions $d_1,d_2,\dots\in\{-1,+1\}$, the
> trolley started at $x^{*}\ge1$ stands at time $t$ on the cell $$k_t \;=\; x^{*} + D_t,\qquad D_t
> \;=\; \sum_{s=1}^{t} d_s,\quad D_0=0\ \ (\text{so } k_0=x^{*}),$$ and then reports $$\rho_t
> \;=\; \mathbf{1}\bigl[c(k_t) < t\bigr]\in\{0,1\}\quad(t\ge1,\ k_t\ge1),$$ where $\mathbf{1}[P]$
> is the indicator of a statement $P$: $1$ (read "Yes") if $P$ holds, $0$ (read "No") if not. Bob
> loses if ever $k_t=0$, and wins by guessing the current cell $k_t$.

Formal reading: `report c k t` is the report of a trolley standing at the integer position `k` at
time `t`: `true` ("Yes") iff `k` is a cell `n ≥ 1` whose label `c n` is below `t`. Positions are
integers, `k_t = x^* + D_t` with `D_t = displacement d t`. A position `k ≤ 0` (the cliff or beyond)
has no label and gives `false`, a value the game never reaches; no compared statement relies on it:
a play stops at cell `0` (`step`), and `consistentStarts` requires `z + D_s ≥ 1`. Losing at the
cliff and winning by a correct guess are part of Definition 2 (`step`).
-/
noncomputable def report (c : Equiv.Perm ℕ+) (k : ℤ) (t : ℕ) : Bool :=
  decide (∃ n : ℕ+, (n : ℤ) = k ∧ (c n : ℕ) < t)

/-- The displacement `D_t = d_1 + ⋯ + d_t` of a sequence of moves `d_1, d_2, …` (Section 2), so
`D_0 = 0`; `displacement` does not read the value `d 0`. A move is a unit of `ℤ`, and the units of
`ℤ` are exactly `1` and `-1` (`Int.units_eq_one_or`), so every move is `-1` or `+1`. -/
def displacement (d : ℕ → ℤˣ) (t : ℕ) : ℤ :=
  ∑ s ∈ Finset.Icc 1 t, (d s : ℤ)

/-- **Section 2, identity tail**

> We say $c$ *has an identity tail* if there is $N$ with $c(n)=n$ for all $n\ge N$.

Formal reading: `N` ranges over `ℕ+` (`N = 1` says that `c` is the identity); letting `N` be any
integer gives the same notion.
-/
def HasIdentityTail (c : Equiv.Perm ℕ+) : Prop :=
  ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → c n = n

/-- An action of Bob at a stage of the play (Definition 2): a move `d ∈ {-1, +1}`, given as a unit
of `ℤ` (the units of `ℤ` are exactly `1` and `-1`, `Int.units_eq_one_or`), or a terminal guess
`g ≥ 1` of the trolley's current cell. -/
inductive Action where
  | move (d : ℤˣ)
  | guess (g : ℕ+)

/-- **Definition 2 (The game model)**

> A *(deterministic) strategy* is a total function $$\sigma:\ \{0,1\}^{<\omega}\ \longrightarrow\
> \{-1,+1\}\ \sqcup\ \bigl(\{\mathsf{guess}\}\times \mathbb{N}^+\bigr),$$ assigning to each finite
> report history $h_m=(\rho_1,\dots,\rho_m)\in\{0,1\}^{<\omega}$ either a move
> $d_{m+1}\in\{-1,+1\}$ or a terminal guess $(\mathsf{guess},g)$ of the trolley's current cell;
> the action at stage $m$ depends only on $h_m$. The *play of $\sigma$ against a start $z\ge1$*
> runs from $D_0=0$: at stage $m$ with history $h_m$, if $\sigma(h_m)=(\mathsf{guess},g)$ the play
> stops, *winning* iff $g=z+D_m$; if $\sigma(h_m)=d$ then $D_{m+1}=D_m+d$, and the play stops with
> a loss if $z+D_{m+1}=0$ (the cliff), else it appends $\rho_{m+1}=\mathbf{1}[c(z+D_{m+1})<m{+}1]$
> and continues. The strategy *wins on $z$* if its play against $z$ stops with a win at some
> finite stage. *Bob wins* (for this $c$) if there is a single strategy $\sigma$ that wins on
> every start $x^{*}\ge1$ ($\exists\sigma\,\forall x^{*}\ge1$).

Formal reading: a report history `h_m = (ρ_1, …, ρ_m)` is a `List Bool` in chronological order,
`true` meaning `1` ("Yes"), and a strategy is any function from histories to actions. The play is
`play` (one stage is `step`), "wins on `z`" is `WinsOn`, and "Bob wins" is `BobWins`. The stage of a
running play is the length of its history; a guess made on `(ρ_1, …, ρ_m)` happens at time `m`, and
a guess at time `0`, on the empty history, is allowed.
-/
def Strategy : Type :=
  List Bool → Action

/-- The state of a play (Definition 2): running at stage `m`, with displacement `D = D_m` and
history `h = (ρ_1, …, ρ_m)` (so `m` is the length of `h`), or stopped with a win or with a loss. -/
inductive PlayState where
  | running (D : ℤ) (h : List Bool)
  | won
  | lost

/-- One stage of the play of `σ` against the start `z` (Definition 2). On `σ h = guess g` the play
stops, winning iff `g = z + D`. On `σ h = move d` the displacement becomes `D + d`; the play stops
with a loss if `z + (D + d) = 0` (the cliff), and otherwise appends the report
`ρ_{m+1} = report c (z + (D + d)) (m + 1)`, where `m` is the length of `h`. A stopped play stays
stopped. -/
noncomputable def step (c : Equiv.Perm ℕ+) (σ : Strategy) (z : ℕ+) : PlayState → PlayState
  | .running D h =>
    match σ h with
    | .guess g => if (g : ℤ) = z + D then .won else .lost
    | .move d =>
      if (z : ℤ) + (D + d) = 0 then .lost
      else .running (D + d) (h ++ [report c (z + (D + d)) (h.length + 1)])
  | .won => .won
  | .lost => .lost

/-- The play of `σ` against the start `z` after `m` stages, from the displacement `D_0 = 0` and the
empty history (Definition 2). A guess made at stage `m` shows in `play c σ z (m + 1)`. -/
noncomputable def play (c : Equiv.Perm ℕ+) (σ : Strategy) (z : ℕ+) (m : ℕ) : PlayState :=
  (step c σ z)^[m] (.running 0 [])

/-- The strategy `σ` wins on the start `z` (Definition 2): its play against `z` stops with a win at
some finite stage. -/
def WinsOn (c : Equiv.Perm ℕ+) (σ : Strategy) (z : ℕ+) : Prop :=
  ∃ m, play c σ z m = .won

/-- Bob wins for `c` (Definition 2): a single strategy wins on every start `x^* ≥ 1`
(`∃ σ, ∀ x^*`). -/
def BobWins (c : Equiv.Perm ℕ+) : Prop :=
  ∃ σ : Strategy, ∀ x : ℕ+, WinsOn c σ x

/-- **Definition 3 (Consistent-start set)**

> Fix $\sigma$ and a realized play through time $t$, with displacements $(D_s)_{s\le t}$ and
> reports $(\rho_s)_{s\le t}$. The *consistent-start set* is $$S_t \;=\; \Bigl\{\,z\ge1 \;:\;
> \forall s\in[1,t]\ \ z+D_s\ge1\ \text{ and }\ \mathbf{1}[c(z+D_s)<s]=\rho_s \,\Bigr\},$$ the
> starts that would have stayed on the track and reproduced every report.

Formal reading: `D` and `ρ` are displacements and reports indexed by time (only the times
`s ∈ [1, t]` are read); for a play they are its realized ones. The condition
`report c (z + D s) s = ρ s` is `1[c(z + D_s) < s] = ρ_s`, since `report` computes that indicator at
a cell `z + D_s ≥ 1`. `S_0` is the set of all starts.
-/
def consistentStarts (c : Equiv.Perm ℕ+) (D : ℕ → ℤ) (ρ : ℕ → Bool) (t : ℕ) : Set ℕ+ :=
  {z | ∀ s, 1 ≤ s → s ≤ t → 1 ≤ (z : ℤ) + D s ∧ report c (z + D s) s = ρ s}

/-- The consistent-start set `S_t` computed from an observed history `h = (ρ_1, …, ρ_t)`: `t` is
the length of `h`, and `ρ_s` is the `s`-th entry of `h`, so no compared statement relies on the
default `false`. This is how the walks along record chains (Definition 8), the strategy `H` of
Theorem 13 and the strategy of Theorem 20 evaluate `S_t` ("`S_t` is Bob's information",
Section 4). -/
def consistentStartsOfHistory (c : Equiv.Perm ℕ+) (D : ℕ → ℤ) (h : List Bool) : Set ℕ+ :=
  consistentStarts c D (fun s => h.getD (s - 1) false) h.length

/-- For Remark 4: actions carry the discrete σ-algebra (every set of actions is measurable). -/
instance instMeasurableSpaceAction : MeasurableSpace Action :=
  ⊤

/-- For Remark 4: strategies carry the product σ-algebra, with one coordinate, the action, per
history. A randomized strategy is a probability measure for this σ-algebra. -/
instance instMeasurableSpaceStrategy : MeasurableSpace Strategy :=
  MeasurableSpace.pi

/-- **Section 5, height**

> For a cell $m$ we call $$A(m)\;:=\;c(m)-m$$ its *height*: how far its label sits above its index
> (below it, if the height is negative).

Formal reading: for a cell `m : ℕ+`, the integer `c(m) - m`.
-/
def height (c : Equiv.Perm ℕ+) (m : ℕ+) : ℤ :=
  (c m : ℤ) - m

/-- **Section 5, running maximum**

> We also record how far the labels have climbed so far, with the *running maximum*
> $$M_0\;:=\;0,\qquad M_n\;:=\;\max\{c(1),\dots,c(n)\}\quad(n\ge1).$$

Formal reading: `runningMax c n` is the maximum of `c(k)` over the cells `k ∈ {1, …, n}`, a
`Finset.sup` in `ℕ`; for `n = 0` it is the supremum of the empty set, `0 = M_0`. Here `k.toPNat'`
is `k` read as a positive integer (`k ≥ 1`).
-/
def runningMax (c : Equiv.Perm ℕ+) (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup fun k => (c k.toPNat' : ℕ)

/-- **Equation (1), jump record**

> we call a cell $m\ge1$ a *jump record* if $$c(m)\;\ge\;M_{m-1}+2,$$ (1) that is, if its label is
> at least $2$ and exceeds every earlier label by at least two.

Formal reading: for a cell `m : ℕ+`, `c(m) ≥ M_{m-1} + 2` with `M_{m-1} = runningMax c (m - 1)`
(`m ≥ 1`, so `m - 1` is exact in `ℕ`).
-/
def IsJumpRecord (c : Equiv.Perm ℕ+) (m : ℕ+) : Prop :=
  runningMax c ((m : ℕ) - 1) + 2 ≤ (c m : ℕ)

/-- The cells `m_y` of a sequence `m_1, m_2, …` (Definition 8) as natural numbers, with `m_0 = 0`;
`y.toPNat'` reads a natural number `y ≥ 1` as a start. -/
def chainCell (m : ℕ+ → ℕ+) (y : ℕ) : ℕ :=
  if y = 0 then 0 else m y.toPNat'

/-- `D̂_y = m_y - y` (Definition 8), so `D̂_0 = 0`. Subtraction in `ℕ`, exact for a record chain,
where `m_y ≥ 2y` (Lemma 9(ii)). -/
def chainDisp (m : ℕ+ → ℕ+) (y : ℕ) : ℕ :=
  chainCell m y - y

/-- `δ̂_y = 2⌊(a_y + y)/2⌋` for `y ≥ 1`, where `a_y = A(m_y)` is the height of `m_y`, and `δ̂_0 = 0`
(Definition 8). Division in `ℕ` rounds down; `toNat` is exact when `m_y` is a jump record, whose
height is positive (Lemma 6). -/
def chainDebt (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (y : ℕ) : ℕ :=
  if y = 0 then 0 else 2 * ((height c (m y.toPNat') + y).toNat / 2)

/-- `T_y = D̂_y + δ̂_y` (Definition 8). -/
def chainTime (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (y : ℕ) : ℕ :=
  chainDisp m y + chainDebt c m y

/-- `m_1, m_2, …` is a record chain of `c` (Definition 8): every `m_y` is a jump record, and
`m_y ≥ m_{y-1} + 2` and `δ̂_y ≥ δ̂_{y-1}` for every `y ≥ 1`, where `m_0 = 0`. -/
def IsRecordChain (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) : Prop :=
  (∀ y, IsJumpRecord c (m y)) ∧ ∀ y, 1 ≤ y →
    chainCell m (y - 1) + 2 ≤ chainCell m y ∧ chainDebt c m (y - 1) ≤ chainDebt c m y

open Classical in
/-- The move `d_t` at time `t ≥ 1` of the walk along `m_1, m_2, …` (Definition 8). In the interval
`T_{y-1} < t ≤ T_y` it first hovers, `δ̂_y - δ̂_{y-1}` steps alternating right and left, and then
marches, all right steps. So `d_t = -1` exactly when `t = T_{y-1} + j` with `j` even and
`1 ≤ j ≤ δ̂_y - δ̂_{y-1}`, the second step of a round trip; otherwise `d_t = +1`. -/
noncomputable def chainMove (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (t : ℕ) : ℤˣ :=
  if ∃ y, 1 ≤ y ∧ chainTime c m (y - 1) < t ∧
      t ≤ chainTime c m (y - 1) + (chainDebt c m y - chainDebt c m (y - 1)) ∧
      Even (t - chainTime c m (y - 1)) then -1 else 1

open Classical in
/-- The walk along `m_1, m_2, …` (Definition 8), as Bob's strategy: at a history `h` of length `t`
it guesses the cell `z + D_t` if `S_t = {z}`, and otherwise makes the move `d_{t+1}`. -/
noncomputable def walkAlong (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) : Strategy := fun h =>
  if hS : ∃ z, consistentStartsOfHistory c (displacement (chainMove c m)) h = {z} then
    .guess (((Classical.choose hS : ℕ+) : ℤ) + displacement (chainMove c m) h.length).toNat.toPNat'
  else .move (chainMove c m (h.length + 1))

/-- The records `m_y` of the record walk (Definition 8), with `m_0 = 0`: `m_{y+1}` is the least
`m` that is a jump record `≥ m_y + 2` whose height is at most the height of every jump record
`≥ m_y + 2`, that is, the first jump record of least height among them. If there is no jump record
`≥ m_y + 2` (possible only if `c` has an identity tail), the set is empty and `sInf ∅ = 0`. -/
noncomputable def recordCell (c : Equiv.Perm ℕ+) : ℕ → ℕ
  | 0 => 0
  | y + 1 => sInf {m : ℕ | ∃ k : ℕ+, (k : ℕ) = m ∧ IsJumpRecord c k ∧ recordCell c y + 2 ≤ m ∧
      ∀ k' : ℕ+, IsJumpRecord c k' → recordCell c y + 2 ≤ (k' : ℕ) → height c k ≤ height c k'}

/-- **Definition 8 (Record chains and the record walk)**

> Let $c$ have no identity tail, and put $m_0:=0$. For a sequence $m_1,m_2,\dots$ of jump records,
> one for every start $y=1,2,\dots$, write $a_y:=A(m_y)$ for the height of $m_y$. Put $$\hat
> D_y\;:=\;m_y-y,\qquad \hat\delta_y\;:=\;2\Bigl\lfloor\frac{a_y+y}{2}\Bigr\rfloor,\qquad
> T_y\;:=\;\hat D_y+\hat\delta_y,$$ and $\hat D_0=\hat\delta_0=T_0=0$. Here $\hat\delta_y$ is the
> even one of $a_y+y$ and $a_y+y-1$. At the displacement $\hat D_y$, the start $y$ stands on the
> cell $y+\hat D_y=m_y$. The sequence is a *record chain* if $m_y\ge m_{y-1}+2$ and
> $\hat\delta_y\ge\hat\delta_{y-1}$ for every $y\ge1$. The *walk along* a record chain goes, for
> $y=1,2,\dots$ in turn, from the displacement $\hat D_{y-1}$ at time $T_{y-1}$ to the
> displacement $\hat D_y$ at time $T_y$, in two phases:
> (i) it **hovers**: $(\hat\delta_y-\hat\delta_{y-1})/2$ times, a right step followed by a left
> step bringing it back to $\hat D_{y-1}$;
> (ii) it **marches**: $\hat D_y-\hat D_{y-1}$ right steps.
> Bob follows the walk, and at the first time $t$ at which the consistent-start set is a
> singleton, $S_t=\{z\}$, he guesses the cell $z+D_t$. We define the *record walk* to be the walk
> along the sequence in which each $m_y$ is the first jump record of least height among the jump
> records $m\ge m_{y-1}+2$.

Formal reading: a sequence `m_1, m_2, …` of cells is a function `m : ℕ+ → ℕ+`. `chainCell`,
`chainDisp`, `chainDebt` and `chainTime` give `m_y` (with `m_0 = 0`), `D̂_y`, `δ̂_y` and `T_y`, and
`a_y` is `height c (m y)`. `IsRecordChain c m` says that `m` is a record chain, a sequence of jump
records with the two conditions; one exists only if `c` has no identity tail, since an identity tail
leaves only finitely many jump records (Section 5), so Lemma 9(ii)–(iv) and equation (2) do not
repeat that hypothesis.
`chainMove c m t` is the move `d_t` of the walk along `m`, and `walkAlong c m` is Bob following it:
at a history of length `t` he guesses the cell `z + D_t` (`≥ 1`, since `z` stayed on the track) if
`S_t = {z}`, and otherwise makes the move `d_{t+1}`; a guess ends the play, so he guesses at the
first such time. `recordWalk c` is the walk along `recordCell c`, read as cells. The definitions are
total: they give values for any sequence, and `recordCell` gives `0` (read as the cell `1`) where no
jump record `≥ m_{y-1} + 2` exists, which happens only with an identity tail; no compared statement
relies on these values.
-/
noncomputable def recordWalk (c : Equiv.Perm ℕ+) : Strategy :=
  walkAlong c fun y => (recordCell c y).toPNat'

/-- **Section 6, observation y**

> We call the read at time $T_y$ *observation $y$*.

Formal reading: `observationReport c m y x` is the report of the start `x` at observation `y` of the
walk along `m`: its report at time `T_y`, on the cell `x + D`, where `D` is the walk's displacement
at time `T_y` (equal to `D̂_y` by Lemma 9(iv) when `m` is a record chain).
-/
noncomputable def observationReport (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (y x : ℕ+) : Bool :=
  report c (x + displacement (chainMove c m) (chainTime c m y)) (chainTime c m y)

/-- **Section 7, retrieval time**

> For a winning strategy $\sigma$ and a start $x$, the *retrieval time* $T_\sigma(x)$ is the time
> at which $\sigma$ correctly guesses when the trolley starts at $x$.

Formal reading: `retrievalTime c σ x` is the stage `m` at which the play of `σ` against `x` is
still running and `σ` guesses: a guess made on `(ρ_1, …, ρ_m)` happens at time `m`. If `σ` wins on
`x`, that guess is correct, since a wrong one would lose. If the play never guesses, the value is
`0`. A winning strategy never guesses at time `0`, since that guess, on the empty history, would be
the same for every start; so `0` is never a real retrieval time of a winning strategy, and every
compared statement that uses `retrievalTime` assumes, or states alongside, that `σ` wins.
-/
noncomputable def retrievalTime (c : Equiv.Perm ℕ+) (σ : Strategy) (x : ℕ+) : ℕ :=
  sInf {m | ∃ D h g, play c σ x m = .running D h ∧ σ h = .guess g}

/-- **Section 7, fixed walk**

> We call $\sigma$ a *fixed walk* if its moves form a single sequence $d_1,d_2,\dots$ chosen in
> advance, so that only the guess depends on the reports; the record walk is one.

Formal reading: there is one sequence `d_1, d_2, …` (the definition does not read `d 0`) such that,
on every history of length `m`, `σ` either makes the move `d_{m+1}` or guesses; whether it guesses,
and which cell, may depend on the reports. That the record walk is one is part of Theorem 10.
-/
def IsFixedWalk (σ : Strategy) : Prop :=
  ∃ d : ℕ → ℤˣ, ∀ h : List Bool, σ h = .move (d (h.length + 1)) ∨ ∃ g, σ h = .guess g

open Classical in
/-- The swaps of Section 7 as a function on cells: `n + 1` if `n ∈ P`, `n - 1` if `n ≥ 2` and
`n - 1 ∈ P`, and `n` otherwise. Each case also asks that the other cell of the swap is not in `P`
(`n + 1 ∉ P`, resp. `n ∉ P`): this holds automatically when consecutive elements of `P` differ by
at least `2`, and it makes the function an involution for every `P`. -/
noncomputable def swapLabels (P : Set ℕ) (n : ℕ+) : ℕ+ :=
  if (n : ℕ) ∈ P ∧ (n : ℕ) + 1 ∉ P then n + 1
  else if 1 < n ∧ (n : ℕ) - 1 ∈ P ∧ (n : ℕ) ∉ P then n - 1
  else n

/-- `swapLabels P` is an involution, for every `P`, so `swapPerm P` is a permutation. The lemma is
listed among the compared theorems in `comparator.json`, so that Comparator compares its statement
only: `TrolleyRetrieval.Definitions` repeats this proof, and in a public section its tactic proof
elaborates by default to a private auxiliary lemma named after its module, so the two copies do
not match. -/
theorem swapLabels_involutive (P : Set ℕ) : Function.Involutive (swapLabels P) := by
  intro n
  by_cases hA : (n : ℕ) ∈ P ∧ (n : ℕ) + 1 ∉ P
  · have e1 : swapLabels P n = n + 1 := by simp [swapLabels, hA]
    have hlt : (1 : ℕ+) < n + 1 := PNat.lt_add_left 1 n
    have e2 : swapLabels P (n + 1) = n := by
      apply PNat.eq
      simp [swapLabels, hA, hlt]
    rw [e1, e2]
  · by_cases hB : 1 < n ∧ (n : ℕ) - 1 ∈ P ∧ (n : ℕ) ∉ P
    · have h1 : ((n - 1 : ℕ+) : ℕ) = (n : ℕ) - 1 := by simp [PNat.sub_coe, hB.1]
      have h2 : (n : ℕ) - 1 + 1 = n := by
        have : (1 : ℕ) < n := hB.1
        omega
      have e1 : swapLabels P n = n - 1 := by simp [swapLabels, hB]
      have e2 : swapLabels P (n - 1) = n := by
        apply PNat.eq
        simp [swapLabels, h1, h2, hB]
      rw [e1, e2]
    · have e1 : swapLabels P n = n := by simp [swapLabels, hA, hB]
      rw [e1, e1]

/-- **Section 7, the permutation $c_P$**

> Let $P$ be an infinite set of positive integers whose consecutive elements differ by at least
> $2$, and let $c_P$ swap the labels of the cells $p$ and $p+1$ for every $p\in P$, and fix all
> other cells: $$c_P(p)=p+1,\qquad c_P(p+1)=p\quad(p\in P),\qquad c_P(n)=n\ \ \text{otherwise}.$$

Formal reading: `P` is a set of natural numbers (the paper's positive integers; `0 ∈ P` would play
no role). When consecutive elements of `P` differ by at least `2`, that is, when no `p ∈ P` has
`p + 1 ∈ P` (the paper's hypothesis), `swapPerm P` is exactly `c_P`. Without that hypothesis it is
still a permutation (see `swapLabels`), so it takes no hypothesis argument; every statement about
`c_P` concerns a set `P` in which no two consecutive integers lie.
-/
noncomputable def swapPerm (P : Set ℕ) : Equiv.Perm ℕ+ :=
  Function.Involutive.toPerm (swapLabels P) (swapLabels_involutive P)

/-- The move of the strategy `H` of Theorem 13(b) at the history `h`, when it does not guess: right
once a "Yes" has been reported; before that it hovers, right at even stages and left at odd stages
(right, left, right, left, …). -/
def hoverThenMarchMove (h : List Bool) : ℤˣ :=
  if true ∈ h ∨ Even h.length then 1 else -1

/-- The displacement of `H` after `s` moves along the history `h` (for `s` at most the length of
`h`): the sum of its moves on the prefixes of `h`. -/
def hoverThenMarchDisp (h : List Bool) (s : ℕ) : ℤ :=
  ∑ k ∈ Finset.range s, (hoverThenMarchMove (h.take k) : ℤ)

open Classical in
/-- The adaptive strategy `H` of Theorem 13(b): it hovers (right, left, right, left, …) until the
trolley first reports "Yes", and from then on it steps right at every move; it guesses the cell
`z + D_t` at the first time `t` at which `S_t = {z}`, with `S_t` computed from its own
displacements along the history. -/
noncomputable def hoverThenMarch (c : Equiv.Perm ℕ+) : Strategy := fun h =>
  if hS : ∃ z, consistentStartsOfHistory c (hoverThenMarchDisp h) h = {z} then
    .guess (((Classical.choose hS : ℕ+) : ℤ) + hoverThenMarchDisp h h.length).toNat.toPNat'
  else .move (hoverThenMarchMove h)

/-- The labels `c(1), …, c(N)` of the first `N` cells (Definition 16); `i.succPNat` is the cell
`i + 1`. -/
def labels (c : Equiv.Perm ℕ+) (N : ℕ) : List ℕ+ :=
  (List.range N).map fun i => c i.succPNat

/-- **Definition 16 (Computing from the labels)**

> Let $U$ and $V$ be sets of finite objects, for instance $U$ the set of finite report histories
> and $V$ the set of actions, or $U$ the set of starts and $V$ the set of cells. A *rule* $R$ from
> $U$ to $V$ assigns to every $u\in U$ and every finite list $\ell=(\ell_1,\dots,\ell_N)$ of
> positive integers either a value $R(u;\ell)\in V$ or the request $\mathsf{more}$. For a
> permutation $c$, the rule *answers* $u$ if $R(u;c(1),\dots,c(N))\ne\mathsf{more}$ for some $N$,
> and its *answer* is the value $R_c(u):=R(u;c(1),\dots,c(N))$ for the least such $N$. The rule
> *decides from the labels* of the permutations in a class if, for every $c$ in the class, it
> answers every $u\in U$. An *algorithm* is a rule that is computable as a function of $u$ and
> $\ell$, meaning that a computer program can output its value for any given input. An algorithm
> from finite report histories to actions that decides from the labels of $c$ *computes* the
> strategy $\sigma=R_c$ of Definition 2, and a rule from starts $y\ge1$ to cells *chooses* the
> sequence $m_y=R_c(y)$. Likewise, a rule from times $t\ge1$ to $\{-1,+1\}$ chooses the moves
> $d_t=R_c(t)$.

Formal reading: a rule `R` from `U` to `V` is a function `U → List ℕ+ → Option V`, where `none` is
the request `more`. `answer R c u` is `R_c(u)`: the value of `R u` at the labels `c(1), …, c(N)` for
the least `N` at which it is not `none`, and `none` if there is no such `N`; so `R` answers `u`
exactly when `answer R c u ≠ none`. The statements write that `R` decides from the labels of `c`,
with the answers `f`, as `∀ u, answer R c u = some (f u)`: on report histories (`List Bool`) `R`
then computes the strategy `f`, on starts (`ℕ+`) it chooses the sequence `f`, and on times `t ≥ 1`
(`ℕ+`) it chooses the moves `f`. An algorithm is a rule with `Computable₂ R`: Mathlib's computable
functions, through its encodings of lists, options, pairs, integers and positive integers. A move is
output as the integer `±1`, and an action through `Action.code`.
-/
noncomputable def answer {U V : Type} (R : U → List ℕ+ → Option V) (c : Equiv.Perm ℕ+) (u : U) :
    Option V :=
  R u (labels c (sInf {N | (R u (labels c N)).isSome}))

/-- An action as a value that a program can output (Definition 16): a move `d` as the integer `±1`,
and a guess `g` as the cell `g`. -/
def Action.code : Action → ℤ ⊕ ℕ+
  | .move d => .inl (d : ℤ)
  | .guess g => .inr g

/-- The class `ℐ` of Theorem 18: the involutions (`c (c n) = n` for every `n`) without an identity
tail whose jump records all have height `1` or `5`. -/
def heightOneOrFiveInvolutions : Set (Equiv.Perm ℕ+) :=
  {c | (∀ n, c (c n) = n) ∧ ¬ HasIdentityTail c ∧
    ∀ m, IsJumpRecord c m → height c m = 1 ∨ height c m = 5}

/-- `k` is right for `c` (Proposition 19): `k = 0` and the heights of the jump records of `c` are
unbounded, or `k ≥ 1` and infinitely many jump records of `c` have height `k`. "Unbounded" is
written as unbounded above, which is the same here, since jump records have positive height
(Lemma 6). -/
def IsRightNumber (c : Equiv.Perm ℕ+) (k : ℕ) : Prop :=
  (k = 0 ∧ ∀ B : ℤ, ∃ m, IsJumpRecord c m ∧ B < height c m) ∨
    (1 ≤ k ∧ {m | IsJumpRecord c m ∧ height c m = k}.Infinite)

end TrolleyRetrieval
