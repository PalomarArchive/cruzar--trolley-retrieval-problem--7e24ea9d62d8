/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib

/-!
# The Trolley Retrieval Problem: the Challenge

The compared definitions and statements of the paper *The Trolley Retrieval Problem*, in the
paper's order, with the proofs left as `sorry`. This file imports Mathlib only. Each docstring
whose bold heading names an item of the paper quotes the item verbatim (the `>` lines) and ends
with a *formal reading*: how the Lean encodes the quoted text.

Conventions:
* the labelling is a permutation `c : Equiv.Perm ℕ+`; cells and starts are positive integers
  (`ℕ+`), positions and displacements are integers (`ℤ`), times are natural numbers (`ℕ`), except
  the times `t ≥ 1` that a rule answers (Definition 16, Theorem 18), which are positive integers
  (`ℕ+`);
* a move `d ∈ {-1, +1}` is a unit of `ℤ` (`ℤˣ`, whose only elements are `1` and `-1`);
* a report history `(ρ_1, …, ρ_m)` is a `List Bool` in chronological order, `true` meaning "Yes";
  a guess made on it happens at time `m`, and a guess at time `0` is allowed;
* the order follows the paper except where Lean needs a definition before its use: Definition 2
  comes before Theorem 1 and before the Dichotomy Theorem, which is stated as soon as its
  definitions exist.

Every definition of this file is repeated byte for byte in `TrolleyRetrieval/Definitions.lean`,
which the proofs import.
-/

/-! **The problem (Section 1, boxed statement)**

> A half-infinite track of cells numbered $1,2,3,\dots$ begins right at the edge of a cliff
> indexed by cell $0$. Each cell $n$ carries a label $c(n)$, where $c$ is a fixed permutation of
> the positive integers, so that every positive integer labels exactly one cell. At time $t=0$ an
> invisible trolley stands on one of these cells, $x^{*}\ge1$, and its position is unknown to Bob,
> who must retrieve it. At each subsequent time step $t=1,2,\dots$, Bob picks a direction
> $d_t\in\{-1,+1\}$, the trolley moves to the adjacent cell $k_t$ in the chosen direction, and it
> then reports "Yes" if the label of the new cell is smaller than $t$ (i.e. $c(k_t)<t$) and "No"
> otherwise. At any moment, Bob may guess the trolley's current cell: a correct guess retrieves it
> and wins, while a wrong one loses. If the trolley ever reaches cell $0$, it falls off the cliff
> and Bob instantly loses. Bob knows the labelling $c$ and receives every binary answer, but he
> never sees the trolley's position. *For which permutations $c$ does Bob have a strategy that is
> guaranteed to retrieve the trolley, whatever the hidden start $x^{*}$ may be?*

Formal reading: the answer is the Dichotomy Theorem below (`dichotomy_theorem`): for every
permutation `c : Equiv.Perm ℕ+`, `BobWins c ↔ ¬ HasIdentityTail c`. The setup is `report`
(Section 2) and the game is Definition 2 (`Strategy`, `play`, `WinsOn`, `BobWins`); randomized
strategies are the subject of Remark 4.
-/

@[expose] public section

namespace TrolleyRetrieval

/-! ## Section 2: the setup -/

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

/-! ## Definition 2: the game model -/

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

/-! ## The Dichotomy Theorem (Section 1) and Theorem 1 (Section 3) -/

/-- **Dichotomy Theorem (Section 1)**

> Bob has a strategy guaranteeing retrieval if and only if $c$ has no *identity tail*, that is, if
> there is no $N$ with $c(n)=n$ for all $n\ge N$.

Formal reading: for every permutation `c : Equiv.Perm ℕ+`, `BobWins c` (Definition 2: one
deterministic strategy wins on every start) holds iff `c` has no identity tail. Theorem 1 gives
`→`, Theorem 10 gives `←`, and Remark 4 extends `→` to randomized strategies.
-/
theorem dichotomy_theorem (c : Equiv.Perm ℕ+) : BobWins c ↔ ¬ HasIdentityTail c := by
  sorry

/-- **Theorem 1 (Losing)**

> If $c$ has an identity tail, then Bob has no strategy guaranteeing retrieval.

Formal reading: if `c` has an identity tail, no single deterministic strategy (Definition 2) wins
on every start. Randomized strategies are the subject of Remark 4.
-/
theorem not_bobWins_of_hasIdentityTail (c : Equiv.Perm ℕ+) (hc : HasIdentityTail c) :
    ¬ BobWins c := by
  sorry

/-! ## Section 4: the framework of the winning direction -/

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

open MeasureTheory in
/-- **Remark 4 (Determinism is without loss)**

> The problem asks for "a strategy" without constraining to determinism, while Definition 2
> quantifies over deterministic ones. The restriction costs nothing, and we record the argument
> here. For the winning direction there is nothing to show: Section 6 exhibits a deterministic
> winner. For the losing direction, a randomized strategy amounts to choosing a deterministic
> strategy at random (formally, Bob has perfect recall, so by Kuhn's theorem in its extension to
> infinite games [Aumann1964], his behavioural strategies coincide with mixtures of deterministic
> ones). Fix that choice, and the argument of Theorem 1 applies to the resulting play: either the
> $M$-play falls off, a loss on $M$, or identical reports force an identical guess, correct for at
> most one of the two distinct cells $M+D_t\ne M{+}1{+}D_t$. Thus "wins on $M$" and "wins on
> $M{+}1$" are mutually exclusive for every such choice, $\Pr[\text{win}\mid M]+\Pr[\text{win}\mid
> M{+}1]\le1$, and no randomized strategy guarantees retrieval for every start either. The
> deterministic model is therefore general.

Formal reading: a randomized strategy is a probability measure `μ` on `Strategy`, and
`μ {σ | WinsOn c σ x}` is the probability that it retrieves the trolley from the start `x`. The
first conjunct says that every such win event is measurable for the product σ-algebra on strategies;
in Mathlib `μ` of an arbitrary set is an outer measure, so this makes the probabilities below
genuine. With an identity tail there is one start `M` such that winning on `M` and winning on
`M + 1` exclude each other for every deterministic `σ`, and the two probabilities add up to at most
`1` for every `μ`; so no `μ` wins with probability `1` on every start. The winning direction needs
nothing new: the walk of Theorem 10 is deterministic. A behavioural strategy (one distribution of
actions per history) gives such a `μ`, the product of its distributions. That this product is the
law of the behavioural play is the step the remark attributes to Kuhn's theorem in its extension to
infinite games (Aumann 1964); the paper cites it, and the formalization does not prove it.
-/
theorem randomized_strategies_lose (c : Equiv.Perm ℕ+) (hc : HasIdentityTail c) :
    (∀ x : ℕ+, MeasurableSet {σ : Strategy | WinsOn c σ x}) ∧
    (∃ M : ℕ+, (∀ σ : Strategy, ¬ (WinsOn c σ M ∧ WinsOn c σ (M + 1))) ∧
      ∀ μ : Measure Strategy, IsProbabilityMeasure μ →
        μ {σ | WinsOn c σ M} + μ {σ | WinsOn c σ (M + 1)} ≤ 1) ∧
    ∀ μ : Measure Strategy, IsProbabilityMeasure μ →
      ¬ ∀ x : ℕ+, μ {σ | WinsOn c σ x} = 1 := by
  sorry

/-- **Proposition 5 (Clock finiteness)**

> If the trolley reports "Yes" at time $t$, then $|S_t|\le t-1$; in particular $S_t$, and every
> later consistent-start set, is finite.

Formal reading: stated for any displacements `D` and reports `ρ`, of which a realized play is a
special case. Reports happen at times `t ≥ 1`, and the trolley reports "Yes" at time `t` when
`ρ t = true`. `|S_t|` is `Set.encard`, the cardinality in `ℕ∞`, so the bound also says that `S_t` is
finite. The later sets are `S_{t'}` for `t' ≥ t`, with the same `D` and `ρ`.
-/
theorem clock_finiteness (c : Equiv.Perm ℕ+) (D : ℕ → ℤ) (ρ : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t)
    (hyes : ρ t = true) :
    (consistentStarts c D ρ t).encard ≤ (t - 1 : ℕ) ∧
      ∀ t' ≥ t, (consistentStarts c D ρ t').Finite := by
  sorry

/-! ## Section 5: jump records -/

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

/-- **Lemma 6 (Jump records)**

> Every jump record has positive height. If $c$ has no identity tail, there are infinitely many
> jump records.

Formal reading: every jump record `m` has `height c m > 0`; if `c` has no identity tail, the set of
jump records (a set of cells) is infinite.
-/
theorem jump_records (c : Equiv.Perm ℕ+) :
    (∀ m : ℕ+, IsJumpRecord c m → 0 < height c m) ∧
      (¬ HasIdentityTail c → {m : ℕ+ | IsJumpRecord c m}.Infinite) := by
  sorry

/-- **Lemma 7 (Reading a jump record)**

> Let $m$ be a jump record and $y$ an integer with $1\le y<m$. If at some time $T$ with $c(m)-1\le
> T\le c(m)$ the play has displacement $D_T=m-y$, then at time $T$ the start $y$ reports "No",
> while every start $x$ with $1\le x<y$ reports "Yes".

Formal reading: stated for any displacement sequence `D`, of which a play's is a special case; only
its value `D T` matters. A start `z` reports "Yes" at time `T` when `report c (z + D T) T = true`
(Section 4). Starts are positive (`y x : ℕ+`), so `1 ≤ y` and `1 ≤ x` are built in; `c(m) - 1 ≤ T`
is subtraction in `ℕ`, exact since `c(m) ≥ 1`.
-/
theorem reading_a_jump_record (c : Equiv.Perm ℕ+) (m : ℕ+) (hm : IsJumpRecord c m) (y : ℕ+)
    (hy : y < m) (T : ℕ) (hT : (c m : ℕ) - 1 ≤ T ∧ T ≤ (c m : ℕ)) (D : ℕ → ℤ)
    (hD : D T = (m : ℤ) - y) :
    report c (y + D T) T = false ∧ ∀ x : ℕ+, x < y → report c (x + D T) T = true := by
  sorry

/-! ## Section 6: record chains and the record walk -/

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

/-- **Lemma 9 (i)**

> For every $y\ge1$, (i) applies to the record walk, while (ii)–(iv) apply to the walk along any
> record chain: … the record $m_y$ exists, $m_y\ge m_{y-1}+2$, and $1\le a_1\le a_2\le\cdots$; in
> particular, the sequence $m_1,m_2,\dots$ is a record chain;

Formal reading: for `c` without an identity tail, the record walk's records `m_y = recordCell c y`,
for every `y ≥ 1`: `m_y` is a cell `k` that is a jump record of least height among the jump records
`≥ m_{y-1} + 2`, and every such jump record before `k` is higher, so `k` is the first one of least
height; `m_y ≥ m_{y-1} + 2`; and `1 ≤ a_y ≤ a_{y+1}`. Last, the sequence, read as cells, is a record
chain.
-/
theorem recordWalk_records (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) :
    (∀ y, 1 ≤ y →
      (∃ k : ℕ+, (k : ℕ) = recordCell c y ∧ IsJumpRecord c k ∧
        ∀ k' : ℕ+, IsJumpRecord c k' → recordCell c (y - 1) + 2 ≤ (k' : ℕ) →
          height c k ≤ height c k' ∧ (k' < k → height c k < height c k')) ∧
      recordCell c (y - 1) + 2 ≤ recordCell c y ∧
      1 ≤ height c (recordCell c y).toPNat' ∧
      height c (recordCell c y).toPNat' ≤ height c (recordCell c (y + 1)).toPNat') ∧
    IsRecordChain c fun y => (recordCell c y).toPNat' := by
  sorry

/-- **Lemma 9 (ii)**

> For every $y\ge1$, (i) applies to the record walk, while (ii)–(iv) apply to the walk along any
> record chain: … $m_y\ge2y$, $\hat D_y\ge \hat D_{y-1}+1$ and $\hat\delta_y\ge\hat\delta_{y-1}$,
> so both phases are well defined, the march takes at least one step, and together they take
> exactly $T_y-T_{y-1}\ge1$ steps;

Formal reading: for every record chain `m` and every `y ≥ 1`: `m_y ≥ 2y`, `D̂_{y-1} + 1 ≤ D̂_y`
and `δ̂_{y-1} ≤ δ̂_y`; `δ̂_y - δ̂_{y-1}` is even, so the hover makes `(δ̂_y - δ̂_{y-1})/2` round
trips; its steps and the march's `D̂_y - D̂_{y-1}` steps lead from time `T_{y-1}` exactly to time
`T_y`; and `T_{y-1} + 1 ≤ T_y`. The subtractions are in `ℕ`, exact by the second and third
conjuncts.
-/
theorem walkAlong_phases (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) (y : ℕ)
    (hy : 1 ≤ y) :
    2 * y ≤ chainCell m y ∧
    chainDisp m (y - 1) + 1 ≤ chainDisp m y ∧ chainDebt c m (y - 1) ≤ chainDebt c m y ∧
    Even (chainDebt c m y - chainDebt c m (y - 1)) ∧
    chainTime c m (y - 1) + 2 * ((chainDebt c m y - chainDebt c m (y - 1)) / 2) +
        (chainDisp m y - chainDisp m (y - 1)) = chainTime c m y ∧
    chainTime c m (y - 1) + 1 ≤ chainTime c m y := by
  sorry

/-- **Lemma 9 (iii)**

> For every $y\ge1$, (i) applies to the record walk, while (ii)–(iv) apply to the walk along any
> record chain: … $T_y=c(m_y)$ if $a_y+y$ is even, and $T_y=c(m_y)-1$ if it is odd;

Formal reading: for every record chain `m` and every start `y`: `T_y = c(m_y)` if `a_y + y` is even,
and `T_y = c(m_y) - 1` if it is odd (`c(m_y) - 1` is exact in `ℕ`).
-/
theorem walkAlong_times (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) (y : ℕ+) :
    (Even (height c (m y) + (y : ℤ)) → chainTime c m y = (c (m y) : ℕ)) ∧
    (Odd (height c (m y) + (y : ℤ)) → chainTime c m y = (c (m y) : ℕ) - 1) := by
  sorry

/-- **Lemma 9 (iv)**

> For every $y\ge1$, (i) applies to the record walk, while (ii)–(iv) apply to the walk along any
> record chain: … the displacement never becomes negative, and at time $T_y$ it equals $\hat D_y$.

Formal reading: for every record chain `m`, the displacement `D_t = d_1 + ⋯ + d_t` of the walk along
`m` is `≥ 0` at every time `t`, and equals `D̂_y` at time `T_y` for every `y ≥ 1`.
-/
theorem walkAlong_displacement (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) :
    (∀ t, 0 ≤ displacement (chainMove c m) t) ∧
    ∀ y, 1 ≤ y → displacement (chainMove c m) (chainTime c m y) = chainDisp m y := by
  sorry

/-- **Section 6, observation y**

> We call the read at time $T_y$ *observation $y$*.

Formal reading: `observationReport c m y x` is the report of the start `x` at observation `y` of the
walk along `m`: its report at time `T_y`, on the cell `x + D`, where `D` is the walk's displacement
at time `T_y` (equal to `D̂_y` by Lemma 9(iv) when `m` is a record chain).
-/
noncomputable def observationReport (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (y x : ℕ+) : Bool :=
  report c (x + displacement (chainMove c m) (chainTime c m y)) (chainTime c m y)

/-- **Equation (2), what observation y shows**

> We call the read at time $T_y$ *observation $y$*. At that time the walk is in exactly the
> position that Lemma 7 asks for, with $m=m_y$: the displacement is $m_y-y$ by (iv), the time is
> $c(m_y)$ or $c(m_y)-1$ by (iii), and $y<m_y$ by (ii). So, by Lemma 7, observation $y$ splits the
> starts $x$ as follows: $$\text{at observation } y:\qquad 1\le x<y\ \Longrightarrow\ x \text{
> reports ``Yes''},\qquad x=y\ \Longrightarrow\ x \text{ reports ``No''}.$$ (2)

Formal reading: for every record chain `m` and every start `y`. The first part is the position that
Lemma 7 asks for, at the cell `m_y`: `m_y` is a jump record, `y < m_y`, the walk's displacement at
time `T_y` is `m_y - y`, and `c(m_y) - 1 ≤ T_y ≤ c(m_y)`. The second part is the display (2): at
observation `y`, every start `x < y` reports "Yes" and the start `y` reports "No".
-/
theorem observation_split (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) (y : ℕ+) :
    (IsJumpRecord c (m y) ∧ y < m y ∧
      displacement (chainMove c m) (chainTime c m y) = (m y : ℤ) - (y : ℤ) ∧
      (c (m y) : ℕ) - 1 ≤ chainTime c m y ∧ chainTime c m y ≤ (c (m y) : ℕ)) ∧
    (∀ x : ℕ+, x < y → observationReport c m y x = true) ∧ observationReport c m y y = false := by
  sorry

/-- **Theorem 10 (Walks along record chains win)**

> If $c$ has no identity tail, Bob, following the walk along any record chain, retrieves the
> trolley from every start $x^{*}\ge1$. In particular, the record walk does. His moves do not
> depend on the reports; only his guess does.

Formal reading: for `c` without an identity tail, the walk along every record chain `m`
(`walkAlong c m`, Definition 8) wins on every start, and so does the record walk. The third
conjunct is the last sentence, for every record chain: the walk's moves form one sequence
`d_1, d_2, …` fixed in advance (on every history of length `t` it moves `d_{t+1}` or guesses), and
the reports decide when it guesses and, through `S_t`, which cell it names. This is the definition
of a fixed walk (Section 7), stated inline to keep the paper's order; a development lemma links the
two.
-/
theorem walks_along_record_chains_win (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) :
    (∀ m, IsRecordChain c m → ∀ x : ℕ+, WinsOn c (walkAlong c m) x) ∧
    (∀ x : ℕ+, WinsOn c (recordWalk c) x) ∧
    ∀ m, IsRecordChain c m → ∃ d : ℕ → ℤˣ, ∀ h : List Bool,
      walkAlong c m h = .move (d (h.length + 1)) ∨ ∃ g, walkAlong c m h = .guess g := by
  sorry

/-! ## Section 7: the price of fixing the moves -/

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

/-- **Lemma 12 (Neighbours on swaps)**

> Let $n\ge1$. Two starts on the cells $n$ and $n+1$ at time $t$ report differently exactly when
> $\min\{c_P(n),c_P(n+1)\}<t\le\max\{c_P(n),c_P(n+1)\}$. The time $t=n+1$ always qualifies, and
> every qualifying time other than $n+1$ is $n$ or $n+2$ and satisfies $t-1\in P$.

Formal reading: for any `P ⊆ ℕ` with no two consecutive elements (the spacing hypothesis of `c_P`;
`P` need not be infinite here) and every cell `n ≥ 1`, write `a = c_P(n)` and `b = c_P(n + 1)`. Two
starts on the cells `n` and `n + 1` at time `t` report differently iff `min a b < t ≤ max a b`; the
time `t = n + 1` satisfies this; and every qualifying time other than `n + 1` is `n` or `n + 2`,
with `t - 1 ∈ P` (here `t ≥ 2`, so `t - 1` is exact).
-/
theorem neighbours_on_swaps (P : Set ℕ) (hP : ∀ p ∈ P, p + 1 ∉ P) (n : ℕ+) :
    let a := (swapPerm P n : ℕ)
    let b := (swapPerm P (n + 1) : ℕ)
    (∀ t : ℕ, report (swapPerm P) n t ≠ report (swapPerm P) ((n : ℤ) + 1) t ↔
      min a b < t ∧ t ≤ max a b) ∧
    (min a b < (n : ℕ) + 1 ∧ (n : ℕ) + 1 ≤ max a b) ∧
    ∀ t : ℕ, min a b < t → t ≤ max a b → t ≠ (n : ℕ) + 1 →
      (t = (n : ℕ) ∨ t = (n : ℕ) + 2) ∧ t - 1 ∈ P := by
  sorry

/-- **Theorem 13 (a)**

> Let $P=\{p_1<p_2<\cdots\}$ be an infinite set of odd numbers with $p_1\ge5$ and $p_{j+1}\ge
> p_j+4$ for every $j\ge1$, and let $\mathrm{next}_P(y)=\min\{p\in P: p\ge y\}$. … Every winning
> fixed walk $W$ on $c_P$ has $T_W(x)\ge p_{\lceil x/4\rceil}+1$ for every even start $x\ge4$.

Formal reading: `P ⊆ ℕ` is infinite, its elements are odd and at least `5` (equivalent to: odd, with
`p_1 ≥ 5`), and any two of them differ by at least `4` (equivalent to: `p_{j+1} ≥ p_j + 4` for every
`j ≥ 1`). `p_j` is the `j`-th element of `P` in increasing order, `Nat.nth (· ∈ P) (j - 1)`
(`Nat.nth` counts from `0`), and `⌈x/4⌉₊` is the ceiling. For every fixed walk `W` (Section 7) that
wins on every start of `c_P` and every even start `x ≥ 4`, `T_W(x) ≥ p_{⌈x/4⌉} + 1`. Winning fixed
walks on `c_P` exist (the record walk, Theorem 10, since `c_P` has no identity tail), so the
statement is not vacuous.
-/
theorem fixed_walks_are_slow (P : Set ℕ) (hinf : P.Infinite) (hodd : ∀ p ∈ P, Odd p)
    (h5 : ∀ p ∈ P, 5 ≤ p) (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q)
    (W : Strategy) (hW : IsFixedWalk W) (hwin : ∀ x : ℕ+, WinsOn (swapPerm P) W x)
    (x : ℕ+) (hx : Even (x : ℕ)) (hx4 : 4 ≤ (x : ℕ)) :
    Nat.nth (· ∈ P) (⌈((x : ℕ) : ℚ) / 4⌉₊ - 1) + 1 ≤ retrievalTime (swapPerm P) W x := by
  sorry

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

/-- **Theorem 13 (b)**

> Let $P=\{p_1<p_2<\cdots\}$ be an infinite set of odd numbers with $p_1\ge5$ and $p_{j+1}\ge
> p_j+4$ for every $j\ge1$, and let $\mathrm{next}_P(y)=\min\{p\in P: p\ge y\}$. … The following
> adaptive strategy $H$ wins on $c_P$, with $T_H(x)\le\mathrm{next}_P(x+2)+1$ for every start
> $x\ge1$: it hovers (right, left, right, left, …) until the trolley first reports "Yes", and from
> then on it steps right at every move; it guesses at the first time the consistent-start set is a
> singleton.

Formal reading: the same hypotheses on `P` as in (a); `next_P(y)` is `sInf {p ∈ P | y ≤ p}`, the
minimum of `{p ∈ P : p ≥ y}` (it exists since `P` is infinite). The strategy `H` is
`hoverThenMarch (swapPerm P)`, defined above: it wins on every start of `c_P`, and
`T_H(x) ≤ next_P(x + 2) + 1` for every start `x ≥ 1`.
-/
theorem hoverThenMarch_wins_fast (P : Set ℕ) (hinf : P.Infinite) (hodd : ∀ p ∈ P, Odd p)
    (h5 : ∀ p ∈ P, 5 ≤ p) (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) :
    (∀ x : ℕ+, WinsOn (swapPerm P) (hoverThenMarch (swapPerm P)) x) ∧
    ∀ x : ℕ+, retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) x ≤
      sInf {p ∈ P | (x : ℕ) + 2 ≤ p} + 1 := by
  sorry

/-- **Corollary 14 (An exponential price)**

> Let $P=\{2^k-1:k\ge3\}=\{7,15,31,\dots\}$. On $c_P$, every winning fixed walk $W$ has $T_W(x)\ge
> 2^{\lceil x/4\rceil+2}\ge 4\cdot2^{x/4}$ for every even start $x\ge4$, while the strategy $H$ of
> Theorem 13 has $T_H(x)\le 2x+6$ for every start $x\ge1$.

Formal reading: `P = {2^k - 1 : k ≥ 3}` (subtraction in `ℕ`, exact). For every fixed walk `W` that
wins on every start of `c_P` and every even start `x ≥ 4`: `T_W(x) ≥ 2^(⌈x/4⌉ + 2)`, and
`2^(⌈x/4⌉ + 2) ≥ 4 · 2^(x/4)` in `ℝ` (`2^(x/4)` is the real power). Also `H` wins on every start
and `T_H(x) ≤ 2x + 6`; the paper takes the win of `H` from Theorem 13(b), and it is stated here so
that `T_H` is a genuine retrieval time.
-/
theorem exponential_price :
    let P : Set ℕ := {n | ∃ k ≥ 3, n = 2 ^ k - 1}
    (∀ W : Strategy, IsFixedWalk W → (∀ x : ℕ+, WinsOn (swapPerm P) W x) →
      ∀ x : ℕ+, Even (x : ℕ) → 4 ≤ (x : ℕ) →
        2 ^ (⌈((x : ℕ) : ℚ) / 4⌉₊ + 2) ≤ retrievalTime (swapPerm P) W x ∧
        (4 : ℝ) * 2 ^ (((x : ℕ) : ℝ) / 4) ≤ 2 ^ (⌈((x : ℕ) : ℚ) / 4⌉₊ + 2)) ∧
    (∀ x : ℕ+, WinsOn (swapPerm P) (hoverThenMarch (swapPerm P)) x) ∧
    ∀ x : ℕ+, retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) x ≤ 2 * (x : ℕ) + 6 := by
  sorry

/-- **Corollary 15 (No bound on the price)**

> For every function $g\colon \mathbb{N}^+\to \mathbb{N}^+$ there is a permutation $c_P$ as in
> Theorem 13 on which every winning fixed walk $W$ has $T_W(x)>g(T_H(x))$ for infinitely many
> starts $x$.

Formal reading: for every `g : ℕ+ → ℕ+` there is a set `P` with the hypotheses of Theorem 13 such
that `H` wins on every start of `c_P` (Theorem 13(b), stated so that `T_H` is a genuine retrieval
time) and, for every fixed walk `W` that wins on every start of `c_P`, infinitely many starts `x`
have `T_W(x) > g(T_H(x))`. Here `g` is applied to `T_H(x)` read as a positive integer
(`toPNat'`), which is exact since `T_H(x) ≥ 1`: a winning strategy never guesses at time `0`.
-/
theorem no_bound_on_the_price (g : ℕ+ → ℕ+) :
    ∃ P : Set ℕ, P.Infinite ∧ (∀ p ∈ P, Odd p) ∧ (∀ p ∈ P, 5 ≤ p) ∧
      (∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) ∧
      (∀ x : ℕ+, WinsOn (swapPerm P) (hoverThenMarch (swapPerm P)) x) ∧
      ∀ W : Strategy, IsFixedWalk W → (∀ x : ℕ+, WinsOn (swapPerm P) W x) →
        {x : ℕ+ | (g (retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) x).toPNat' : ℕ) <
          retrievalTime (swapPerm P) W x}.Infinite := by
  sorry

/-! ## Section 8: computing Bob's moves -/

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

/-- **Lemma 17 (The guess can be computed)**

> There is an algorithm that, given a time $t$, displacements $D_1,\dots,D_t$ and reports
> $\rho_1,\dots,\rho_t$, decides from the labels of every permutation whether $S_t$ is finite, and
> if it is, finds $S_t$. In particular, it decides whether $S_t$ is a singleton, and if it is,
> finds its element.

Formal reading: the input `u` lists the pairs `(D_s, ρ_s)` for `s = 1, …, t`, and `S` is the set
`S_t` of Definition 3 for these displacements and reports. One algorithm `R` decides from the labels
of every permutation `c`: its answer `v` is `none` exactly when `S_t` is infinite, and otherwise a
list of the elements of `S_t` in increasing order. So `S_t = {z}` exactly when the answer is `[z]`
(the last line): the answer tells whether `S_t` is a singleton, and gives its element.
-/
theorem the_guess_can_be_computed :
    ∃ R : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+)), Computable₂ R ∧
      ∀ (c : Equiv.Perm ℕ+) (u : List (ℤ × Bool)),
        let S := consistentStartsOfHistory c (fun s => u.unzip.1.getD (s - 1) 0) u.unzip.2
        ∃ v, answer R c u = some v ∧ (v = none ↔ S.Infinite) ∧
          (∀ l, v = some l → l.Pairwise (· < ·) ∧ ∀ z, z ∈ l ↔ z ∈ S) ∧
          ∀ z, S = {z} ↔ v = some [z] := by
  sorry

/-- The class `ℐ` of Theorem 18: the involutions (`c (c n) = n` for every `n`) without an identity
tail whose jump records all have height `1` or `5`. -/
def heightOneOrFiveInvolutions : Set (Equiv.Perm ℕ+) :=
  {c | (∀ n, c (c n) = n) ∧ ¬ HasIdentityTail c ∧
    ∀ m, IsJumpRecord c m → height c m = 1 ∨ height c m = 5}

/-- **Theorem 18 (a)**

> Let $\mathcal I$ be the class of involutions (permutations $c$ with $c(c(n))=n$ for every $n$)
> without an identity tail whose jump records all have height $1$ or $5$. Neither a record chain
> of $c$ nor the moves of a walk along such a chain can be chosen … by a rule, from the labels of
> every $c\in\mathcal I$,

Formal reading: `ℐ` is `heightOneOrFiveInvolutions`, above. No rule, computable or not, has for
every `c ∈ ℐ` answers on all starts that form a record chain of `c` (Definition 8); and no rule has
for every `c ∈ ℐ` answers on all times `t ≥ 1` (`ℕ+`) that are the moves of the walk along some
record chain of `c`. Neither part is vacuous: the proof's involution `W` lies in `ℐ`, and every
member of `ℐ` has record chains (Lemma 9(i)).
-/
theorem no_rule_chooses_a_record_chain :
    (¬ ∃ R : ℕ+ → List ℕ+ → Option ℕ+, ∀ c ∈ heightOneOrFiveInvolutions,
      ∃ m, IsRecordChain c m ∧ ∀ y, answer R c y = some (m y)) ∧
    ¬ ∃ R : ℕ+ → List ℕ+ → Option ℤˣ, ∀ c ∈ heightOneOrFiveInvolutions,
      ∃ m, IsRecordChain c m ∧ ∀ t : ℕ+, answer R c t = some (chainMove c m t) := by
  sorry

/-- **Theorem 18 (b)**

> Let $\mathcal I$ be the class of involutions (permutations $c$ with $c(c(n))=n$ for every $n$)
> without an identity tail whose jump records all have height $1$ or $5$. Neither a record chain
> of $c$ nor the moves of a walk along such a chain can be chosen … by an algorithm, from every
> program computing some $c\in\mathcal I$.

Formal reading: `ℐ` is `heightOneOrFiveInvolutions`, and programs are Mathlib's `Nat.Partrec.Code`.
A program `p` computes `c` if it halts on every cell `n` with the output `c(n)`, cells and labels
read as natural numbers (the paragraph after Definition 16); nothing is asked at the input `0`. An
algorithm given a program is a partial function `E` of the program, whose code it may use, and of
the input, with `Partrec₂ E`; it has to answer only on programs of members of `ℐ`. No such `E`
gives, on every program of every `c ∈ ℐ`, a record chain of `c`; and none gives the moves of a walk
along one, a move being output as the integer `±1`. Programs of members of `ℐ` exist, since the
proof's `W` is computable.
-/
theorem no_algorithm_chooses_a_record_chain_from_programs :
    (¬ ∃ E : Nat.Partrec.Code → ℕ+ →. ℕ+, Partrec₂ E ∧
      ∀ c ∈ heightOneOrFiveInvolutions, ∀ p : Nat.Partrec.Code,
        (∀ n : ℕ+, p.eval n = Part.some (c n : ℕ)) →
          ∃ m, IsRecordChain c m ∧ ∀ y, E p y = Part.some (m y)) ∧
    ¬ ∃ E : Nat.Partrec.Code → ℕ+ →. ℤˣ,
      (Partrec₂ fun p t => (E p t).map fun d : ℤˣ => (d : ℤ)) ∧
      ∀ c ∈ heightOneOrFiveInvolutions, ∀ p : Nat.Partrec.Code,
        (∀ n : ℕ+, p.eval n = Part.some (c n : ℕ)) →
          ∃ m, IsRecordChain c m ∧ ∀ t : ℕ+, E p t = Part.some (chainMove c m t) := by
  sorry

/-- `k` is right for `c` (Proposition 19): `k = 0` and the heights of the jump records of `c` are
unbounded, or `k ≥ 1` and infinitely many jump records of `c` have height `k`. "Unbounded" is
written as unbounded above, which is the same here, since jump records have positive height
(Lemma 6). -/
def IsRightNumber (c : Equiv.Perm ℕ+) (k : ℕ) : Prop :=
  (k = 0 ∧ ∀ B : ℤ, ∃ m, IsJumpRecord c m ∧ B < height c m) ∨
    (1 ≤ k ∧ {m | IsJumpRecord c m ∧ height c m = k}.Infinite)

/-- **Proposition 19 (One number is enough)**

> Call a natural number $k$ *right* for a permutation $c$ if either $k=0$ and the heights of the
> jump records of $c$ are unbounded, or $k\ge1$ and infinitely many jump records of $c$ have
> height $k$. Every permutation without an identity tail has at least one right number, and there
> is an algorithm that, given $k$ and a start $y$, chooses a record chain of every permutation
> without an identity tail for which $k$ is right. The walk along this chain, with the guess of
> Lemma 17, is a winning fixed walk.

Formal reading: "right" is `IsRightNumber`, above. Every `c` without an identity tail has a right
number; and one algorithm `R`, given `k` and a start `y`, decides from the labels of every `c`
without an identity tail for which `k` is right, its answers `m_y` forming a record chain `m` of
`c`. The walk along `m` (Definition 8) is a fixed walk (Section 7) that wins on every start; its
guess, at the first time `S_t` is a singleton, is the one that Lemma 17's algorithm computes; the
statement does not assert this, which follows from the definition of the walk and Lemma 17.
-/
theorem one_number_is_enough :
    (∀ c : Equiv.Perm ℕ+, ¬ HasIdentityTail c → ∃ k, IsRightNumber c k) ∧
    ∃ R : ℕ × ℕ+ → List ℕ+ → Option ℕ+, Computable₂ R ∧
      ∀ c : Equiv.Perm ℕ+, ¬ HasIdentityTail c → ∀ k, IsRightNumber c k →
        ∃ m, IsRecordChain c m ∧ (∀ y, answer R c (k, y) = some (m y)) ∧
          IsFixedWalk (walkAlong c m) ∧ ∀ x : ℕ+, WinsOn c (walkAlong c m) x := by
  sorry

/-- **Theorem 20 (Adapting once is enough)**

> There is an algorithm that computes, from the labels alone, a winning strategy for every
> permutation without an identity tail. Until the first "Yes" its moves are fixed in advance, and
> after it they depend only on the time of that report.

Formal reading: one algorithm `R`, computable through `Action.code`, decides from the labels of
every `c` without an identity tail and computes a strategy `σ` that wins on every start. The second
sentence: on the histories without a "Yes" the moves form one sequence `d`, which holds for every
strategy, since such a history is a run of "No"s, one for each length; on a history with a "Yes"
the move at time `t` depends only on `t` and on the time of the first "Yes", `h.idxOf true + 1`.
The guess may use every report.
-/
theorem adapting_once_is_enough :
    ∃ R : List Bool → List ℕ+ → Option Action,
      (Computable₂ fun h ℓ => (R h ℓ).map Action.code) ∧
      ∀ c : Equiv.Perm ℕ+, ¬ HasIdentityTail c →
        ∃ σ : Strategy, (∀ h, answer R c h = some (σ h)) ∧ (∀ x : ℕ+, WinsOn c σ x) ∧
          (∃ d : ℕ → ℤˣ, ∀ h, true ∉ h → σ h = .move (d (h.length + 1)) ∨ ∃ g, σ h = .guess g) ∧
          ∃ e : ℕ → ℕ → ℤˣ, ∀ h, true ∈ h →
            σ h = .move (e (h.idxOf true + 1) (h.length + 1)) ∨ ∃ g, σ h = .guess g := by
  sorry

end TrolleyRetrieval
