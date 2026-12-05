/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib
public import TrolleyRetrieval.Model

/-!
# Section 3 of the paper: the losing condition

Theorem 1, an identity tail defeats Bob, proved as in the paper, one supporting lemma per step of
its proof. Suppose `c(n) = n` for all `n ≥ N`, and fix an even `M ≥ 2N`.
* The labels below the tail (`identityTail_labels_below`, the proof's first paragraph): `c`
  permutes `{1, …, N-1}`, so every cell `m ≤ N` carries a label `c(m) ≤ N`.
* The key step (`identityTail_reports_agree`): under any play that keeps the trolley started at `M`
  on the track, the starts `M` and `M + 1` produce identical reports at every step, by the proof's
  cases (i) `M + D_t ≥ N`, where only `t = M + 1 + D_t` could separate them and parity forbids it,
  and (ii) `M + D_t ≤ N - 1`, where both report "Yes".
* The conclusion (`not_winsOn_and_winsOn_succ`): a deterministic strategy that sees identical
  reports makes the same moves and the same guess against both starts (lockstep, in `Model`), so it
  wins on at most one of them. Hence `not_bobWins_of_hasIdentityTail`.

Remark 4 (in Section 4 of the paper; here, because it reuses Theorem 1's argument): the win events
are measurable (`measurableSet_winsOn`), and `randomized_strategies_lose` follows from the
exclusivity above. `randomized_strategies_lose_infinitePi` applies it to the product of the
distributions of a behavioural strategy.
-/

@[expose] public section

namespace TrolleyRetrieval

/-! ## Theorem 1 -/

/-- The first paragraph of the proof of Theorem 1, the labels below the tail: if `c` fixes every
cell `n ≥ N` ("Suppose `c(n) = n` for all `n ≥ N`"), then, since `c` permutes `ℕ+`, it permutes
`{1, …, N-1}`; in particular `c(m) ≤ N - 1` for all `m ≤ N - 1`, and so every cell `m ≤ N` carries
a label `c(m) ≤ N`. Here `N` is a cell (`N : ℕ+`). The set `{1, …, N-1}` is the set of cells `m`
with `m ≤ N - 1` (subtraction in `ℕ`, exact since `N ≥ 1`; the set is empty when `N = 1`), and
"it permutes `{1, …, N-1}`" is `Set.BijOn`: `c` maps that set into itself, injectively and onto. The
second and third conjuncts are the "in particular" and the "and so". -/
theorem identityTail_labels_below (c : Equiv.Perm ℕ+) (N : ℕ+)
    (hN : ∀ n : ℕ+, N ≤ n → c n = n) :
    Set.BijOn c {m : ℕ+ | (m : ℕ) ≤ (N : ℕ) - 1} {m : ℕ+ | (m : ℕ) ≤ (N : ℕ) - 1} ∧
    (∀ m : ℕ+, (m : ℕ) ≤ (N : ℕ) - 1 → (c m : ℕ) ≤ (N : ℕ) - 1) ∧
    ∀ m : ℕ+, m ≤ N → c m ≤ N := by
  -- a cell below `N` cannot be sent to a fixed cell `≥ N`, by injectivity; nor can `c⁻¹` send it
  -- there, since `c` fixes that cell
  have hmaps : ∀ m : ℕ+, m < N → c m < N := by
    intro m hm
    by_contra h
    have hfix : c (c m) = c m := hN _ (not_lt.mp h)
    rw [c.injective hfix] at h
    exact h hm
  have hmaps' : ∀ m : ℕ+, m < N → c.symm m < N := by
    intro m hm
    by_contra h
    have hfix : c (c.symm m) = c.symm m := hN _ (not_lt.mp h)
    rw [Equiv.apply_symm_apply] at hfix
    rw [← hfix] at h
    exact h hm
  have hS : ∀ m : ℕ+, (m : ℕ) ≤ (N : ℕ) - 1 ↔ m < N := by
    intro m
    have := m.pos
    rw [← PNat.coe_lt_coe]
    omega
  refine ⟨⟨fun m hm => ?_, fun m _ m' _ h => c.injective h, fun m hm => ?_⟩,
    fun m hm => (hS _).mpr (hmaps m ((hS m).mp hm)), fun m hm => ?_⟩
  · exact (hS _).mpr (hmaps m ((hS m).mp hm))
  · exact ⟨c.symm m, (hS _).mpr (hmaps' m ((hS m).mp hm)), Equiv.apply_symm_apply c m⟩
  · rcases lt_or_eq_of_le hm with h | h
    · exact le_of_lt (hmaps m h)
    · rw [h, hN N le_rfl]

/-- The key step of the proof of Theorem 1, proved by the proof's cases (i) and (ii): with `c`
fixing every cell `n ≥ N` (`N` a cell, as above) and an even start `M ≥ 2N` (`M : ℕ+`), under any
play that keeps the trolley started at `M` on the track, the starts `M` and `M + 1` produce
identical reports at every step. A play is given by its moves `d_1, d_2, … ∈ {-1, +1}` (Section 2)
up to a time `T`, its length: the moves of a strategy's play (Definition 2), up to any stage at
which it is running, form such a sequence (`playMove`), and every such sequence is the play of the
fixed walk making those moves. The play keeps the trolley started at `M` on the track if
`M + D_t ≥ 1` at every time `1 ≤ t ≤ T`. The conclusion, at every such time `t`: the trolley
started at `M + 1` is on the track too (`M + 1 + D_t ≥ 1`, the proof's next sentence), and the two
starts report the same, `1[c(M + D_t) < t] = 1[c(M + 1 + D_t) < t]` (`report`). Case (i) uses the
parity `D_t ≡ t (mod 2)` (`displacement_parity`); case (ii) uses the bound `t ≥ |D_t|`
(`abs_displacement_le`), which Section 2 notes. -/
theorem identityTail_reports_agree (c : Equiv.Perm ℕ+) (N : ℕ+)
    (hN : ∀ n : ℕ+, N ≤ n → c n = n) (M : ℕ+) (hM : Even (M : ℕ)) (hMN : 2 * N ≤ M)
    (d : ℕ → ℤˣ) (T : ℕ) (hsafe : ∀ t, 1 ≤ t → t ≤ T → 1 ≤ (M : ℤ) + displacement d t) :
    ∀ t, 1 ≤ t → t ≤ T → 1 ≤ (M : ℤ) + 1 + displacement d t ∧
      report c (M + displacement d t) t = report c (M + 1 + displacement d t) t := by
  intro t ht htT
  have hpos := hsafe t ht htT
  have habs := abs_displacement_le d t
  have hpar := displacement_parity d t
  rw [abs_le] at habs
  unfold Int.ModEq at hpar
  obtain ⟨r, hr⟩ := hM
  have hMN' : 2 * (N : ℕ) ≤ (M : ℕ) := by
    have h := PNat.coe_le_coe _ _ |>.mpr hMN
    rwa [PNat.mul_coe] at h
  -- the trolley started at `M + 1` stands one cell to the right: safe whenever `M` is
  refine ⟨by omega, ?_⟩
  -- the trolley started at `M` stands on the cell `n = M + j`, with `j = D_t`
  obtain ⟨n, hn⟩ := exists_pnat_of_one_le hpos
  have hn₁ : ((n + 1 : ℕ+) : ℤ) = M + 1 + displacement d t := by
    push_cast
    omega
  rw [← hn, ← hn₁, report_coe, report_coe, decide_eq_decide]
  obtain ⟨-, -, hle⟩ := identityTail_labels_below c N hN
  rcases le_or_gt N n with hNn | hnN
  · -- (i) `M + j ≥ N`: both cells lie in the identity region, and the reports could differ only
    -- at `t = M + 1 + j`; then `j ≡ t (mod 2)` would make `M` odd
    have h₁ : c (n + 1) = n + 1 := hN _ (le_trans hNn (le_of_lt (PNat.lt_add_right n 1)))
    rw [hN n hNn, h₁, PNat.add_coe, PNat.one_coe]
    constructor
    · intro h
      by_contra h'
      omega
    · intro h
      omega
  · -- (ii) `M + j ≤ N - 1`: both cells lie in `{1, …, N}`, so both labels are `≤ N`, while
    -- `j ≤ N - 1 - M ≤ -N - 1` gives `t ≥ |j| ≥ N + 1`: both report Yes
    have hnN' : (n : ℕ) < N := hnN
    have hcn : (c n : ℕ) ≤ N := PNat.coe_le_coe _ _ |>.mpr (hle n (le_of_lt hnN))
    have hcn₁ : (c (n + 1) : ℕ) ≤ N :=
      PNat.coe_le_coe _ _ |>.mpr (hle (n + 1) ((PNat.coe_le_coe _ _).mp (by push_cast; omega)))
    constructor <;> intro _ <;> omega

/-- The end of the proof of Theorem 1, which Remark 4 reuses: with `c`, `N` and `M` as in the key
step, no deterministic strategy wins on both starts `M` and `M + 1`. If `σ` wins on `M`, its play
against `M` reaches a correct guess `g = M + D_t` at some stage `t` without falling off, so it keeps
the trolley started at `M` on the track; by the key step, the start `M + 1` stays on the track and
reproduces every report, so `σ` makes the same moves and the same guess against `M + 1` (lockstep),
and there the guess is wrong, since `M + D_t ≠ M + 1 + D_t`. -/
theorem not_winsOn_and_winsOn_succ (c : Equiv.Perm ℕ+) (N : ℕ+)
    (hN : ∀ n : ℕ+, N ≤ n → c n = n) (M : ℕ+) (hM : Even (M : ℕ)) (hMN : 2 * N ≤ M)
    (σ : Strategy) : ¬ (WinsOn c σ M ∧ WinsOn c σ (M + 1)) := by
  rintro ⟨hwin, hwin₁⟩
  obtain ⟨k, D, h, g, hk, hσ, hg⟩ := winsOn_iff.mp hwin
  have hagree := identityTail_reports_agree c N hN M hM hMN (playMove c σ M) k
    (fun t _ htk => one_le_add_displacement_playMove hk htk)
  have hmem : M + 1 ∈ consistentStarts c (displacement (playMove c σ M))
      (fun s => report c (M + displacement (playMove c σ M) s) s) k := by
    intro s hs hsk
    obtain ⟨hpos, hrep⟩ := hagree s hs hsk
    push_cast
    exact ⟨hpos, hrep.symm⟩
  have hk₁ : play c σ (M + 1) k = .running D h := play_eq_of_mem_consistentStarts hk hmem
  have hne : ¬ ((g : ℤ) = ((M + 1 : ℕ+) : ℤ) + D) := by
    push_cast
    omega
  have hlost : play c σ (M + 1) (k + 1) = .lost := by
    rw [play_succ, hk₁]
    simp only [step, hσ, hne, ↓reduceIte]
  exact not_winsOn_of_play_lost hlost hwin₁

/-- `2N` is even. The proofs of Theorem 1 and Remark 4 take the start `M = 2N`, an even `M ≥ 2N`. -/
theorem even_two_mul_pnat (N : ℕ+) : Even ((2 * N : ℕ+) : ℕ) := by
  rw [PNat.mul_coe]
  exact even_two_mul _

/-- **Theorem 1 (Losing)**

> If $c$ has an identity tail, then Bob has no strategy guaranteeing retrieval.

Formal reading: if `c` has an identity tail, no single deterministic strategy (Definition 2) wins
on every start. Randomized strategies are the subject of Remark 4.

Proof, as in the paper: take `N` with `c(n) = n` for all `n ≥ N`, and the even start `M = 2N`. A
strategy that won on every start would win on both `M` and `M + 1`, which
`not_winsOn_and_winsOn_succ` excludes.
-/
theorem not_bobWins_of_hasIdentityTail (c : Equiv.Perm ℕ+) (hc : HasIdentityTail c) :
    ¬ BobWins c := by
  obtain ⟨N, hN⟩ := hc
  rintro ⟨σ, hσ⟩
  exact not_winsOn_and_winsOn_succ c N hN (2 * N) (even_two_mul_pnat N) le_rfl σ ⟨hσ _, hσ _⟩

/-! ## Remark 4 -/

section Measurability

open MeasureTheory

/-- Play states carry the discrete σ-algebra, for the measurability of the win events. -/
local instance : MeasurableSpace PlayState :=
  ⊤

/-- Every play state is a measurable singleton, the σ-algebra being discrete. -/
local instance : MeasurableSingletonClass PlayState :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- There are countably many play states: a running state is an integer and a list of reports. -/
local instance : Countable PlayState := by
  let f : PlayState → (ℤ × List Bool) ⊕ Bool := fun
    | .running D h => .inl (D, h)
    | .won => .inr true
    | .lost => .inr false
  refine Function.Injective.countable (f := f) ?_
  intro a b hab
  cases a <;> cases b <;> simp_all [f]

/-- The state of the play against `x` at stage `m` is a measurable function of the strategy: it
depends on the actions of the strategy on finitely many histories only. -/
theorem measurable_play (c : Equiv.Perm ℕ+) (x : ℕ+) (m : ℕ) :
    Measurable fun σ : Strategy => play c σ x m := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have hstep : Measurable fun p : Strategy × PlayState => step c p.1 x p.2 := by
      refine measurable_from_prod_countable_left fun s => ?_
      cases s with
      | running D h =>
        have hcomp : (fun σ : Strategy => step c σ x (.running D h)) =
            (fun a : Action => step c (fun _ => a) x (.running D h)) ∘ fun σ : Strategy => σ h :=
          rfl
        change Measurable fun σ : Strategy => step c σ x (.running D h)
        rw [hcomp]
        exact measurable_from_top.comp (measurable_pi_apply h)
      | won => exact measurable_const
      | lost => exact measurable_const
    have hplay : (fun σ : Strategy => play c σ x (m + 1)) =
        (fun p : Strategy × PlayState => step c p.1 x p.2) ∘ fun σ => (σ, play c σ x m) :=
      funext fun σ => play_succ m
    rw [hplay]
    exact hstep.comp (measurable_id.prodMk ih)

/-- The win events `{σ | WinsOn c σ x}` are measurable: a countable union over the stages `m` of
the events that the play against `x` has stopped with a win at stage `m`. -/
theorem measurableSet_winsOn (c : Equiv.Perm ℕ+) (x : ℕ+) :
    MeasurableSet {σ : Strategy | WinsOn c σ x} := by
  have h : {σ : Strategy | WinsOn c σ x} =
      ⋃ m, (fun σ : Strategy => play c σ x m) ⁻¹' {PlayState.won} := by
    ext σ
    simp [WinsOn]
  rw [h]
  exact MeasurableSet.iUnion fun m => measurable_play c x m (measurableSet_singleton _)

end Measurability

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

Proof, as in the remark: with `N` as in Theorem 1 and `M = 2N`, the argument of Theorem 1
(`not_winsOn_and_winsOn_succ`) makes the two win events disjoint for every deterministic strategy,
so their probabilities add up to the probability of their union, at most `1`; and two
probabilities equal to `1` would add up to `2`. The paper gives no proof of the measurability of
the win events (the first conjunct); its proof here, `measurableSet_winsOn`, is the formalization's
own.
-/
theorem randomized_strategies_lose (c : Equiv.Perm ℕ+) (hc : HasIdentityTail c) :
    (∀ x : ℕ+, MeasurableSet {σ : Strategy | WinsOn c σ x}) ∧
    (∃ M : ℕ+, (∀ σ : Strategy, ¬ (WinsOn c σ M ∧ WinsOn c σ (M + 1))) ∧
      ∀ μ : Measure Strategy, IsProbabilityMeasure μ →
        μ {σ | WinsOn c σ M} + μ {σ | WinsOn c σ (M + 1)} ≤ 1) ∧
    ∀ μ : Measure Strategy, IsProbabilityMeasure μ →
      ¬ ∀ x : ℕ+, μ {σ | WinsOn c σ x} = 1 := by
  obtain ⟨N, hN⟩ := hc
  have hexcl : ∀ σ : Strategy, ¬ (WinsOn c σ (2 * N) ∧ WinsOn c σ (2 * N + 1)) :=
    not_winsOn_and_winsOn_succ c N hN (2 * N) (even_two_mul_pnat N) le_rfl
  have hsum : ∀ μ : Measure Strategy, IsProbabilityMeasure μ →
      μ {σ | WinsOn c σ (2 * N)} + μ {σ | WinsOn c σ (2 * N + 1)} ≤ 1 := by
    intro μ hμ
    have hdisj : Disjoint {σ : Strategy | WinsOn c σ (2 * N)} {σ | WinsOn c σ (2 * N + 1)} :=
      Set.disjoint_left.mpr fun σ h₁ h₂ => hexcl σ ⟨h₁, h₂⟩
    rw [← measure_union hdisj (measurableSet_winsOn c _)]
    exact prob_le_one
  refine ⟨measurableSet_winsOn c, ⟨2 * N, hexcl, hsum⟩, fun μ hμ hall => ?_⟩
  have h := hsum μ hμ
  rw [hall, hall] at h
  norm_num at h

open MeasureTheory in
/-- **Remark 4 for the product of a behavioural strategy's distributions.** A behavioural strategy
gives, at each history `h`, a probability distribution `β h` on the actions. The product of these
distributions, `Measure.infinitePi β`, is a probability measure on deterministic strategies, so
Remark 4 (`randomized_strategies_lose`) applies to it: with an identity tail there is a start `M`
on which and on `M + 1` it wins with probabilities that add up to at most `1`, and it does not win
with probability `1` on every start.

What this does not prove: that `Measure.infinitePi β` is the law of the behavioural strategy's own
random play, in which the action at each history reached is drawn from `β h`. That is the step the
paper attributes to Kuhn's theorem in its extension to infinite games (Aumann 1964), Bob having
perfect recall; the paper cites it, and it is not formalized here. This lemma is not one of the
compared statements.
-/
theorem randomized_strategies_lose_infinitePi (c : Equiv.Perm ℕ+) (hc : HasIdentityTail c)
    (β : List Bool → Measure Action) [∀ h, IsProbabilityMeasure (β h)] :
    let μ : Measure Strategy := Measure.infinitePi β
    IsProbabilityMeasure μ ∧
      (∃ M : ℕ+, μ {σ | WinsOn c σ M} + μ {σ | WinsOn c σ (M + 1)} ≤ 1) ∧
      ¬ ∀ x : ℕ+, μ {σ | WinsOn c σ x} = 1 := by
  intro μ
  have hμ : IsProbabilityMeasure μ := Measure.instIsProbabilityMeasureForallInfinitePi β
  obtain ⟨-, ⟨M, -, hsum⟩, hnot⟩ := randomized_strategies_lose c hc
  exact ⟨hμ, ⟨M, hsum μ hμ⟩, hnot μ hμ⟩

end TrolleyRetrieval
