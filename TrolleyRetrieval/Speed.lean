/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib
public import TrolleyRetrieval.RecordWalk

/-!
# Section 7 of the paper: the price of fixing the moves

Lemma 12 (`neighbours_on_swaps`), Theorem 13 (`fixed_walks_are_slow`, `hoverThenMarch_wins_fast`)
and Corollaries 14 and 15 (`exponential_price`, `no_bound_on_the_price`), compared, proved as in the
paper, with the Challenge's statements. The retrieval time (`retrievalTime`), fixed walks
(`IsFixedWalk`), the permutation `c_P` (`swapLabels`, `swapPerm`) and the strategy `H` of
Theorem 13(b) (`hoverThenMarchMove`, `hoverThenMarchDisp`, `hoverThenMarch`) are the Challenge's
definitions, copied in `TrolleyRetrieval.Definitions`. No compared statement relies on the junk
values of `retrievalTime` or on `swapPerm` for a `P` with two consecutive elements. Lemmas about
`T_σ(x)` assume that `σ` wins or that the play reaches a guess (`retrievalTime_eq_of_guess` covers a
wrong guess too); lemmas about the labels of `c_P`, that no two consecutive integers lie in `P`.

* Retrieval times. A play stops at its guess, so the retrieval time of a winning strategy is the
  stage of its correct guess (`retrievalTime_eq_of_guess`, `retrievalTime_spec`). The neighbour
  bound: in the play against `x` the start `x + 1` leaves `S` only when `x` and `x + 1` report
  differently (`succ_mem_consistentStarts_iff`), and since a winning strategy guesses only when
  `S_t` is a singleton (the converse of the win condition, Section 4,
  `consistentStarts_eq_singleton_of_guess`), `T_σ(x)` is at least that time
  (`exists_report_ne_le_retrievalTime`).
* Permutations made of swaps. The labels of `c_P` (`swapPerm_cases`, `swapPerm_bounds`,
  `swapPerm_of_mem`, `swapPerm_of_pred_mem`, `swapPerm_of_fixed`). `c_P` has no identity tail
  (`swapPerm_not_hasIdentityTail`), so the record walk is a winning fixed walk on it
  (`recordWalk_isFixedWalk_and_wins_swapPerm`), and Theorem 13(a) is not vacuous
  (`exists_winning_fixedWalk`). Lemma 12, and the appointment rule (`appointment`), from Lemma 12
  and the parity of the debt.
* Theorem 13(a), in the steps of the paper's proof. Along a fixed walk the moves, hence the
  displacement and the debt, are the same for every start (`playMove_of_fixedWalk`). The first
  time `τ(y)` at which `y` and `y + 1` report differently (`firstSplit`) is at most `T_W(y)` and is
  an appointment (`firstSplit_spec`). At most two even starts share a time
  (`appointments_at_one_time`), and `y + 4 ≤ y'` orders the appointments (`appointments_in_order`).
  Then the count.
* Theorem 13(b). The play of `H`, for every permutation: the bridge between `H` and Section 4
  (`historyMove_hoverThenMarch`, `hoverThenMarch_consistentStarts`) and the step of `H`
  (`hoverThenMarch_step`). Then the paper's three steps. Hovering: the moves of `H`
  (`hoverMarchMove`), `firstHoverYes` (the paper's `F(z)`), `report_hover`, the play until `S_t` is
  a singleton (`hoverThenMarch_play`, `hoverThenMarch_wins_at`), `hoverMarchStarts_hover`; before
  the trolley's first "Yes" `H` does not guess, by the labels (`le_firstHoverYes`,
  `hoverMarchStarts_before_first_yes`). The classes, on `c_P`: the fixed cells
  (`swapPerm_fixed_cells`), the table, row by row (`TableRow`, `tableRow_pred` and the five lemmas
  after it, with its columns `firstHoverYes_eq_min`), the pairs (`start_cases`,
  `swapPerm_pair_cells`), the values of `F` on the classes, increasing in their smallest starts
  (`classStart`, `classValue`, `classValue_lt`), and the classes of equal `F`
  (`firstHoverYes_classes`). Marching: `hoverThenMarch_single`, `hoverMarchStarts_march`,
  `hoverThenMarch_swap_pair` and, through `report_swapPerm`, `hoverThenMarch_fixed_pair`. The fact
  `T_H(p - 1) = p + 2`, from inside the proof, for Corollary 15
  (`retrievalTime_hoverThenMarch_pred`).
* Corollary 14: `P = {2^k - 1 : k ≥ 3}` meets the hypotheses of Theorem 13 (`powSubOne_hyps`),
  `p_j = 2^{j+2} - 1` (`nth_powSubOne`), and `next_P(y) ≤ max {7, 2y}` (`nextP_powSubOne_le`).
* Corollary 15: the choice of `P` (`priceSeq`, `priceSeq_spec`), whose elements in increasing order
  are the chosen sequence (`nth_range_of_strictMono`).
-/

@[expose] public section

namespace TrolleyRetrieval

/-! ## Retrieval times and the neighbour bound -/

section RetrievalTimes

variable {c : Equiv.Perm ℕ+} {σ : Strategy} {x : ℕ+}

/-- A play stops at its guess: if the play of `σ` against `x` is running at the stage `T` and `σ`
guesses there, then `T` is the only stage at which the play is running with `σ` guessing, so
`T_σ(x) = T` (`retrievalTime`; a guess made on `(ρ_1, …, ρ_T)` happens at time `T`). -/
theorem retrievalTime_eq_of_guess {T : ℕ} {D : ℤ} {h : List Bool} {g : ℕ+}
    (hT : play c σ x T = .running D h) (hg : σ h = .guess g) : retrievalTime c σ x = T := by
  -- after a guess the play has stopped, with a win or a loss
  have hstop : ∀ {m : ℕ} {D' : ℤ} {h' : List Bool} {g' : ℕ+}, play c σ x m = .running D' h' →
      σ h' = .guess g' → ∀ n, m < n → ∀ D'' h'', play c σ x n ≠ .running D'' h'' := by
    intro m D' h' g' hm hg' n hmn D'' h'' hn
    have hsucc : play c σ x (m + 1) = .won ∨ play c σ x (m + 1) = .lost := by
      rw [play_succ, hm]
      simp only [step, hg']
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hsucc with hw | hl
    · rw [play_won_of_le hw hmn] at hn
      cases hn
    · rw [play_lost_of_le hl hmn] at hn
      cases hn
  have hset : {m | ∃ D h g, play c σ x m = .running D h ∧ σ h = .guess g} = {T} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨D', h', g', hm, hg'⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hstop hm hg' T hlt D h hT
      · exact hstop hT hg m hgt D' h' hm
    · rintro rfl
      exact ⟨D, h, g, hT, hg⟩
  unfold retrievalTime
  rw [hset, csInf_singleton]

/-- A winning strategy's retrieval time is a time at which it guesses, correctly (Section 7: "the
time at which `σ` correctly guesses"): if `σ` wins on `x`, then at the stage `T_σ(x)` the play of
`σ` against `x` is running, with a displacement `D` and a history `h`, and `σ` guesses the trolley's
current cell `x + D` there. -/
theorem retrievalTime_spec (hwin : WinsOn c σ x) :
    ∃ D h g, play c σ x (retrievalTime c σ x) = .running D h ∧ σ h = .guess g ∧
      (g : ℤ) = x + D := by
  obtain ⟨m, D, h, g, hm, hg, hgx⟩ := winsOn_iff.mp hwin
  rw [retrievalTime_eq_of_guess hm hg]
  exact ⟨D, h, g, hm, hg, hgx⟩

/-- The neighbour bound of Section 7, its first part: in the play against `x`, the start `x + 1`
cannot leave the consistent-start set by falling off the cliff, since it stands one cell to the
right of the trolley, which stays on the track while the play runs. So, while the play is running
at the stage `t`, `x + 1 ∈ S_t` exactly when `x` and `x + 1` reported alike at every time
`1 ≤ s ≤ t`: it leaves only at the first time at which they report differently. -/
theorem succ_mem_consistentStarts_iff {t : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c σ x t = .running D h) :
    x + 1 ∈ consistentStarts c (displacement (playMove c σ x))
        (fun s => report c (x + displacement (playMove c σ x) s) s) t ↔
      ∀ s, 1 ≤ s → s ≤ t → report c ((x : ℤ) + 1 + displacement (playMove c σ x) s) s =
        report c (x + displacement (playMove c σ x) s) s := by
  have hcoe : ((x + 1 : ℕ+) : ℤ) = (x : ℤ) + 1 := by push_cast; ring
  constructor
  · intro hx s hs hst
    have := (hx s hs hst).2
    rw [hcoe] at this
    exact this
  · intro hrep s hs hst
    have hpos := one_le_add_displacement_playMove hplay hst
    refine ⟨by rw [hcoe]; omega, ?_⟩
    rw [hcoe]
    exact hrep s hs hst

/-- The end of the neighbour bound of Section 7 ("`T_σ(x)` is at least that time"): if `σ` wins on
every start, then along the play against `x` the starts `x` and `x + 1` report differently at some
time `1 ≤ s ≤ T_σ(x)`. At `T_σ(x)` the play is running and `σ` guesses (`retrievalTime_spec`), so
`S_{T_σ(x)} = {x}` by the converse of the win condition (Section 4), and `x + 1` has left it. -/
theorem exists_report_ne_le_retrievalTime (hwin : ∀ z, WinsOn c σ z) :
    ∃ s, 1 ≤ s ∧ s ≤ retrievalTime c σ x ∧
      report c ((x : ℤ) + 1 + displacement (playMove c σ x) s) s ≠
        report c (x + displacement (playMove c σ x) s) s := by
  obtain ⟨D, h, g, hT, hg, -⟩ := retrievalTime_spec (hwin x)
  have hS := consistentStarts_eq_singleton_of_guess hwin hT hg
  have hx1 : x + 1 ∉ consistentStarts c (displacement (playMove c σ x))
      (fun s => report c (x + displacement (playMove c σ x) s) s) (retrievalTime c σ x) := by
    rw [hS, Set.mem_singleton_iff]
    exact (PNat.lt_add_right x 1).ne'
  rw [succ_mem_consistentStarts_iff hT] at hx1
  push Not at hx1
  exact hx1

end RetrievalTimes

/-! ## Permutations made of swaps -/

section Swaps

variable {P : Set ℕ}

/-- `swapPerm P` acts as `swapLabels P`. -/
theorem swapPerm_apply (P : Set ℕ) (n : ℕ+) : swapPerm P n = swapLabels P n :=
  rfl

/-- The labels of `c_P` (Section 7), under the paper's hypothesis that no two consecutive integers
lie in `P`, in its three cases: `c_P(n) = n + 1` if `n ∈ P`; `c_P(n) = n - 1` if `n - 1 ∈ P` and
`n ≥ 2` (then `n ∉ P`); and `c_P(n) = n` otherwise (`n ∉ P`, and `n - 1 ∉ P` or `n = 1`). -/
theorem swapPerm_cases (hP : ∀ p ∈ P, p + 1 ∉ P) (n : ℕ+) :
    ((n : ℕ) ∈ P ∧ (swapPerm P n : ℕ) = n + 1) ∨
    ((n : ℕ) ∉ P ∧ (n : ℕ) - 1 ∈ P ∧ 2 ≤ (n : ℕ) ∧ (swapPerm P n : ℕ) = n - 1) ∨
    ((n : ℕ) ∉ P ∧ ¬ ((n : ℕ) - 1 ∈ P ∧ 2 ≤ (n : ℕ)) ∧ (swapPerm P n : ℕ) = n) := by
  have hlt : 1 < n ↔ 1 < (n : ℕ) := by rw [← PNat.coe_lt_coe, PNat.one_coe]
  rw [swapPerm_apply]
  by_cases h1 : (n : ℕ) ∈ P
  · left
    have hA : (n : ℕ) ∈ P ∧ (n : ℕ) + 1 ∉ P := ⟨h1, hP _ h1⟩
    refine ⟨h1, ?_⟩
    simp only [swapLabels, ite_eq_left hA, PNat.add_coe, PNat.one_coe]
  · right
    have hA : ¬ ((n : ℕ) ∈ P ∧ (n : ℕ) + 1 ∉ P) := fun h => h1 h.1
    by_cases h2 : (n : ℕ) - 1 ∈ P ∧ 2 ≤ (n : ℕ)
    · left
      have hB : 1 < n ∧ (n : ℕ) - 1 ∈ P ∧ (n : ℕ) ∉ P := ⟨hlt.mpr (by omega), h2.1, h1⟩
      refine ⟨h1, h2.1, h2.2, ?_⟩
      simp only [swapLabels, ite_eq_right hA, ite_eq_left hB]
      rw [PNat.sub_coe, ite_eq_left hB.1, PNat.one_coe]
    · right
      have hB : ¬ (1 < n ∧ (n : ℕ) - 1 ∈ P ∧ (n : ℕ) ∉ P) :=
        fun h => h2 ⟨h.2.1, by have := hlt.mp h.1; omega⟩
      refine ⟨h1, h2, ?_⟩
      simp only [swapLabels, ite_eq_right hA, ite_eq_right hB]

/-- `c_P` moves every label by at most one cell: `n - 1 ≤ c_P(n) ≤ n + 1`; and `c_P(n) = n + 1`
exactly when `n ∈ P`. -/
theorem swapPerm_bounds (hP : ∀ p ∈ P, p + 1 ∉ P) (n : ℕ+) :
    (n : ℕ) - 1 ≤ swapPerm P n ∧ (swapPerm P n : ℕ) ≤ n + 1 ∧
      ((swapPerm P n : ℕ) = n + 1 ↔ (n : ℕ) ∈ P) := by
  rcases swapPerm_cases hP n with ⟨h1, h⟩ | ⟨h1, -, -, h⟩ | ⟨h1, -, h⟩
  · exact ⟨by omega, by omega, by simp [h, h1]⟩
  · exact ⟨by omega, by omega, by simp only [h1, iff_false]; omega⟩
  · exact ⟨by omega, by omega, by simp only [h1, iff_false]; omega⟩

/-- The label of a cell `n ∈ P` is `n + 1`. -/
theorem swapPerm_of_mem (hP : ∀ p ∈ P, p + 1 ∉ P) {n : ℕ+} (h : (n : ℕ) ∈ P) :
    (swapPerm P n : ℕ) = n + 1 :=
  (swapPerm_bounds hP n).2.2.mpr h

/-- The label of a cell `n ≥ 2` with `n - 1 ∈ P` is `n - 1`. -/
theorem swapPerm_of_pred_mem (hP : ∀ p ∈ P, p + 1 ∉ P) {n : ℕ+} (h : (n : ℕ) - 1 ∈ P)
    (h2 : 2 ≤ (n : ℕ)) : (swapPerm P n : ℕ) = n - 1 := by
  rcases swapPerm_cases hP n with ⟨h1, -⟩ | ⟨-, -, -, h3⟩ | ⟨-, h3, -⟩
  · have := hP _ h
    rw [Nat.sub_add_cancel (by omega)] at this
    exact absurd h1 this
  · exact h3
  · exact absurd ⟨h, h2⟩ h3

/-- A fixed cell: if `n ∉ P` and `n - 1 ∉ P`, the label of `n` is `n`. -/
theorem swapPerm_of_fixed (hP : ∀ p ∈ P, p + 1 ∉ P) {n : ℕ+} (h : (n : ℕ) ∉ P)
    (h' : (n : ℕ) - 1 ∉ P) : (swapPerm P n : ℕ) = n := by
  rcases swapPerm_cases hP n with ⟨h1, -⟩ | ⟨-, h3, -, -⟩ | ⟨-, -, h3⟩
  · exact absurd h1 h
  · exact absurd h3 h'
  · exact h3

/-- `c_P` has no identity tail (Section 7, "Permutations made of swaps": "It has no identity tail,
so Bob can retrieve the trolley (Theorem 10)"), for an infinite `P` without two consecutive
elements: beyond any `N` there is an element `p ∈ P`, and `c_P(p) = p + 1 ≠ p`. -/
theorem swapPerm_not_hasIdentityTail (hinf : P.Infinite) (hP : ∀ p ∈ P, p + 1 ∉ P) :
    ¬ HasIdentityTail (swapPerm P) := by
  rintro ⟨N, hN⟩
  obtain ⟨p, hp, hNp⟩ := hinf.exists_gt (N : ℕ)
  have hp0 : 0 < p := by have := N.pos; omega
  have hfix := hN ⟨p, hp0⟩ ((PNat.coe_le_coe N ⟨p, hp0⟩).mp hNp.le)
  have hval := (swapPerm_bounds hP ⟨p, hp0⟩).2.2.mpr hp
  rw [hfix] at hval
  simp at hval

/-- The record walk is a winning fixed walk on `c_P`, for an infinite `P` without two consecutive
elements: `c_P` has no identity tail (`swapPerm_not_hasIdentityTail`), so Theorem 10 and Lemma 9(i)
apply, with the last conjunct read through `isFixedWalk_iff` (`recordWalk_isFixedWalk_and_wins`). -/
theorem recordWalk_isFixedWalk_and_wins_swapPerm (hinf : P.Infinite) (hP : ∀ p ∈ P, p + 1 ∉ P) :
    IsFixedWalk (recordWalk (swapPerm P)) ∧
      ∀ x : ℕ+, WinsOn (swapPerm P) (recordWalk (swapPerm P)) x :=
  recordWalk_isFixedWalk_and_wins _ (swapPerm_not_hasIdentityTail hinf hP)

/-- Under the hypotheses of Theorem 13, no two consecutive integers lie in `P` (its elements differ
by at least `4`), the hypothesis of `c_P`. -/
theorem not_succ_mem_of_gap (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) :
    ∀ p ∈ P, p + 1 ∉ P :=
  fun p hp hp1 => by have := hgap p hp (p + 1) hp1 (by omega); omega

/-- Theorem 13(a) is not vacuous: for an infinite `P` whose elements differ by at least `4`, the
record walk is a winning fixed walk on `c_P` (`recordWalk_isFixedWalk_and_wins_swapPerm`). -/
theorem exists_winning_fixedWalk (hinf : P.Infinite)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) :
    ∃ W : Strategy, IsFixedWalk W ∧ ∀ x : ℕ+, WinsOn (swapPerm P) W x :=
  ⟨_, recordWalk_isFixedWalk_and_wins_swapPerm hinf (not_succ_mem_of_gap hgap)⟩

end Swaps

/-- **Lemma 12 (Neighbours on swaps)**

> Let $n\ge1$. Two starts on the cells $n$ and $n+1$ at time $t$ report differently exactly when
> $\min\{c_P(n),c_P(n+1)\}<t\le\max\{c_P(n),c_P(n+1)\}$. The time $t=n+1$ always qualifies, and
> every qualifying time other than $n+1$ is $n$ or $n+2$ and satisfies $t-1\in P$.

Formal reading: for any `P ⊆ ℕ` with no two consecutive elements (the spacing hypothesis of `c_P`;
`P` need not be infinite here) and every cell `n ≥ 1`, write `a = c_P(n)` and `b = c_P(n + 1)`. Two
starts on the cells `n` and `n + 1` at time `t` report differently iff `min a b < t ≤ max a b`; the
time `t = n + 1` satisfies this; and every qualifying time other than `n + 1` is `n` or `n + 2`,
with `t - 1 ∈ P` (here `t ≥ 2`, so `t - 1` is exact).

Proof, as in the paper. The start on the cell `n` reports "Yes" when `c_P(n) < t`, and the other one
when `c_P(n + 1) < t` (`report_coe`); so the reports differ exactly when `t` lies between the two
labels. If `n ∈ P`, the labels are `n + 1` and `n`, and the only qualifying time is `n + 1`.
Otherwise `c_P(n)` is `n - 1` if `n ≥ 2` and `n - 1 ∈ P`, and `n` if not, while `c_P(n + 1)` is
`n + 2` if `n + 1 ∈ P` and `n + 1` if not (`swapPerm_cases`). So `n + 1` qualifies, and any other
qualifying time is `n`, with `n - 1 ∈ P`, or `n + 2`, with `n + 1 ∈ P`.
-/
theorem neighbours_on_swaps (P : Set ℕ) (hP : ∀ p ∈ P, p + 1 ∉ P) (n : ℕ+) :
    let a := (swapPerm P n : ℕ)
    let b := (swapPerm P (n + 1) : ℕ)
    (∀ t : ℕ, report (swapPerm P) n t ≠ report (swapPerm P) ((n : ℤ) + 1) t ↔
      min a b < t ∧ t ≤ max a b) ∧
    (min a b < (n : ℕ) + 1 ∧ (n : ℕ) + 1 ≤ max a b) ∧
    ∀ t : ℕ, min a b < t → t ≤ max a b → t ≠ (n : ℕ) + 1 →
      (t = (n : ℕ) ∨ t = (n : ℕ) + 2) ∧ t - 1 ∈ P := by
  dsimp only
  have hn0 := n.pos
  -- the start on the cell `n` reports Yes when `c_P(n) < t`, the other one when `c_P(n + 1) < t`
  have hrep : ∀ t, report (swapPerm P) ((n : ℤ) + 1) t =
      decide ((swapPerm P (n + 1) : ℕ) < t) := by
    intro t
    rw [← report_coe]
    congr 1
  refine ⟨fun t => ?_, ?_⟩
  · -- so the reports differ exactly when `t` lies between the two labels
    rw [report_coe, hrep, ne_eq, decide_eq_decide]
    omega
  · -- the labels of the cells `n` and `n + 1`
    have hn1 : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := PNat.add_coe n 1
    have hA := swapPerm_cases hP n
    have hB := swapPerm_cases hP (n + 1)
    rw [hn1, Nat.add_sub_cancel] at hB
    generalize (swapPerm P n : ℕ) = a at hA ⊢
    generalize (swapPerm P (n + 1) : ℕ) = b at hB ⊢
    rcases hA with ⟨h1, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩
    · -- `n ∈ P`: the labels are `n + 1` and `n`, and the only qualifying time is `n + 1`
      have hr : (n : ℕ) + 1 ∉ P := hP _ h1
      rcases hB with ⟨h4, -⟩ | ⟨-, -, -, rfl⟩ | ⟨-, h5, -⟩
      · exact absurd h4 hr
      · exact ⟨by omega, fun t h6 h7 h8 => absurd (show t = (n : ℕ) + 1 by omega) h8⟩
      · exact absurd ⟨h1, by omega⟩ h5
    · -- `n ≥ 2` and `n - 1 ∈ P`: `c_P(n) = n - 1`, so any other qualifying time is `n`, or `n + 2`
      -- if `n + 1 ∈ P`
      rcases hB with ⟨h4, rfl⟩ | ⟨-, h5, -, -⟩ | ⟨-, -, rfl⟩
      · refine ⟨by omega, fun t h6 h7 h8 => ?_⟩
        rcases (show t = (n : ℕ) ∨ t = (n : ℕ) + 2 by omega) with rfl | rfl
        · exact ⟨Or.inl rfl, h2⟩
        · exact ⟨Or.inr rfl, by simpa using h4⟩
      · exact absurd h5 h1
      · refine ⟨by omega, fun t h6 h7 h8 => ?_⟩
        obtain rfl : t = (n : ℕ) := by omega
        exact ⟨Or.inl rfl, h2⟩
    · -- otherwise `c_P(n) = n`, and any other qualifying time is `n + 2`, with `n + 1 ∈ P`
      rcases hB with ⟨h4, rfl⟩ | ⟨-, h5, -, -⟩ | ⟨-, -, rfl⟩
      · refine ⟨by omega, fun t h6 h7 h8 => ?_⟩
        obtain rfl : t = (n : ℕ) + 2 := by omega
        exact ⟨Or.inr rfl, by simpa using h4⟩
      · exact absurd h5 h1
      · exact ⟨by omega, fun t h6 h7 h8 => absurd (show t = (n : ℕ) + 1 by omega) h8⟩

/-- The appointment rule (Section 7, after Lemma 12): let no two consecutive integers lie in `P`,
let `d` be a sequence of moves with displacement `D_t`, and let `x` be an even start that stands on
a cell at time `t` (`x + D_t ≥ 1`, as in a play against `x` that is still running). If `x` and the
start `x + 1` report differently at time `t`, then `t - 1 ∈ P`, and the debt `δ_t` (`debt d t`,
Section 4) is `x` or `x + 2`. The two starts stand on the cells `n = x + D_t` and `n + 1`, so by
Lemma 12 the time `t` is `n + 1`, `n` or `n + 2`, at which the debt `δ_t = t - D_t = t - n + x` is
`x + 1`, `x` or `x + 2`. The debt is even (`debt_nonneg_even_monotone`), so an even start cannot use
the first case, and the other qualifying times have `t - 1 ∈ P`. -/
theorem appointment {P : Set ℕ} (hP : ∀ p ∈ P, p + 1 ∉ P) (d : ℕ → ℤˣ) {x : ℕ+}
    (hx : Even (x : ℕ)) {t : ℕ} (hpos : 1 ≤ (x : ℤ) + displacement d t)
    (hne : report (swapPerm P) ((x : ℤ) + 1 + displacement d t) t ≠
      report (swapPerm P) (x + displacement d t) t) :
    t - 1 ∈ P ∧ (debt d t = x ∨ debt d t = x + 2) := by
  -- the start `x` stands on the cell `n = x + D_t`, and `x + 1` on the cell `n + 1`
  obtain ⟨n, hcoe⟩ := exists_pnat_of_one_le hpos
  obtain ⟨hL1, -, hL3⟩ := neighbours_on_swaps P hP n
  have hcoe1 : (x : ℤ) + 1 + displacement d t = ((n : ℕ) : ℤ) + 1 := by rw [hcoe]; ring
  rw [hcoe1, ← hcoe, ne_comm] at hne
  have hq := (hL1 t).mp hne
  -- the debt `δ_t = t - D_t` is even, and `x` is even, so `t ≠ n + 1`
  have heven := ((debt_nonneg_even_monotone d).1 t).2.1
  have hx' : (x : ℕ) % 2 = 0 := Nat.even_iff.mp hx
  rw [Int.even_iff] at heven
  unfold debt at heven ⊢
  have htn : t ≠ (n : ℕ) + 1 := by omega
  obtain ⟨ht, hmem⟩ := hL3 t hq.1 hq.2 htn
  refine ⟨hmem, ?_⟩
  rcases ht with ht | ht
  · left
    omega
  · right
    omega

/-! ## Theorem 13(a): fixed walks are slow -/

section FixedWalks

variable {c : Equiv.Perm ℕ+} {W : Strategy} {d : ℕ → ℤˣ}

/-- The moves of a fixed walk along any of its plays are its sequence `d`: let `W` make the move
`d_{m+1}` on every history of length `m` on which it does not guess (`IsFixedWalk`), and let its
play against `z` be running at the stage `t`. Then the play's moves at the times `1 ≤ s ≤ t` are
`d_s`. So, while the play runs, its displacement is `D_s = d_1 + ⋯ + d_s` and its debt is
`debt d s`, the same whichever start the trolley has (the proof of Theorem 13(a)). -/
theorem playMove_of_fixedWalk
    (hd : ∀ h : List Bool, W h = .move (d (h.length + 1)) ∨ ∃ g, W h = .guess g) {z : ℕ+} {t : ℕ}
    {D : ℤ} {h : List Bool} (hplay : play c W z t = .running D h) {s : ℕ} (hs : 1 ≤ s)
    (hst : s ≤ t) : playMove c W z s = d s := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  -- the play was running at the stage `s + 1`, after a move made at the stage `s`
  obtain ⟨D', h', hs'⟩ := play_running_of_le hplay hst
  obtain ⟨D₀, h₀, d₀, hm, hσ, -, -, -⟩ := play_succ_eq_running hs'
  have hlen := play_running_length hm
  -- that move is the walk's `d_{s+1}`
  rcases hd h₀ with hmove | ⟨g, hguess⟩
  · rw [hσ, hlen] at hmove
    simp only [playMove, Nat.add_sub_cancel, hm, hσ]
    exact Action.move.inj hmove
  · rw [hσ] at hguess
    cases hguess

/-- Along a running play of a fixed walk with the sequence `d`, the play's displacement is that of
`d`, at every time up to the play's stage (`playMove_of_fixedWalk`). -/
theorem displacement_playMove_of_fixedWalk
    (hd : ∀ h : List Bool, W h = .move (d (h.length + 1)) ∨ ∃ g, W h = .guess g) {z : ℕ+} {t : ℕ}
    {D : ℤ} {h : List Bool} (hplay : play c W z t = .running D h) {s : ℕ} (hst : s ≤ t) :
    displacement (playMove c W z) s = displacement d s :=
  displacement_congr fun _ hk hks => playMove_of_fixedWalk hd hplay hk (hks.trans hst)

end FixedWalks

/-- The first time at which the starts `y` and `y + 1` report differently under the displacements
`D`: `τ(y)` in the proof of Theorem 13(a), where `D` is the displacement of a fixed walk. Its value
is `0` if they never report differently; no compared statement relies on that value, since the proof
of Theorem 13(a) reads `τ(y)` only where they do (`firstSplit_spec`). -/
noncomputable def firstSplit (c : Equiv.Perm ℕ+) (D : ℕ → ℤ) (y : ℤ) : ℕ :=
  sInf {s | 1 ≤ s ∧ report c (y + 1 + D s) s ≠ report c (y + D s) s}

/-- If the starts `y` and `y + 1` report differently at a time `s ≥ 1`, then `τ(y)` is a time at
which they do, with `1 ≤ τ(y) ≤ s`. -/
theorem firstSplit_mem {c : Equiv.Perm ℕ+} {D : ℕ → ℤ} {y : ℤ} {s : ℕ} (hs : 1 ≤ s)
    (hne : report c (y + 1 + D s) s ≠ report c (y + D s) s) :
    1 ≤ firstSplit c D y ∧ firstSplit c D y ≤ s ∧
      report c (y + 1 + D (firstSplit c D y)) (firstSplit c D y) ≠
        report c (y + D (firstSplit c D y)) (firstSplit c D y) := by
  have hmem : s ∈ {s | 1 ≤ s ∧ report c (y + 1 + D s) s ≠ report c (y + D s) s} := ⟨hs, hne⟩
  exact ⟨(Nat.sInf_mem ⟨s, hmem⟩).1, Nat.sInf_le hmem, (Nat.sInf_mem ⟨s, hmem⟩).2⟩

section Appointments

variable {P : Set ℕ} {W : Strategy} {d : ℕ → ℤˣ}

/-- The first step of the proof of Theorem 13(a): let `W` be a fixed walk with the sequence `d`
(displacement `D`) that wins on every start of `c_P`, and let `y ≥ 1` be an even start. The first
time `τ(y)` at which the starts `y` and `y + 1` report differently along `W` exists, and
`T_W(y) ≥ τ(y)`, by the neighbour bound (`exists_report_ne_le_retrievalTime`, along the play against
`y`, whose displacement is `D` while it runs, `displacement_playMove_of_fixedWalk`). At the time
`τ(y)` the play against `y` is still running, so `y` stands on the cell `y + D_{τ(y)} ≥ 1`, and the
appointment rule applies: `τ(y) = p(y) + 1` for some `p(y) ∈ P`, and `W`'s debt at the time `τ(y)`
is `y` or `y + 2`. -/
theorem firstSplit_spec (hP : ∀ p ∈ P, p + 1 ∉ P)
    (hd : ∀ h : List Bool, W h = .move (d (h.length + 1)) ∨ ∃ g, W h = .guess g)
    (hwin : ∀ x : ℕ+, WinsOn (swapPerm P) W x) {y : ℕ} (hy1 : 1 ≤ y) (hy : Even y) :
    1 ≤ firstSplit (swapPerm P) (displacement d) y ∧
      firstSplit (swapPerm P) (displacement d) y ≤ retrievalTime (swapPerm P) W ⟨y, hy1⟩ ∧
      firstSplit (swapPerm P) (displacement d) y - 1 ∈ P ∧
      (debt d (firstSplit (swapPerm P) (displacement d) y) = y ∨
        debt d (firstSplit (swapPerm P) (displacement d) y) = y + 2) := by
  -- the play against `y` is running at the stage `T_W(y)`, with the walk's displacement
  obtain ⟨D, h, g, hT, -, -⟩ := retrievalTime_spec (hwin ⟨y, hy1⟩)
  have hdisp : ∀ s ≤ retrievalTime (swapPerm P) W ⟨y, hy1⟩,
      displacement (playMove (swapPerm P) W ⟨y, hy1⟩) s = displacement d s :=
    fun s hs => displacement_playMove_of_fixedWalk hd hT hs
  -- by the neighbour bound, `y` and `y + 1` report differently at some time `s ≤ T_W(y)`
  obtain ⟨s, hs1, hsT, hne⟩ := exists_report_ne_le_retrievalTime (σ := W) (x := ⟨y, hy1⟩) hwin
  simp only [PNat.mk_coe] at hne
  rw [hdisp s hsT] at hne
  -- so `τ(y)`, the first such time, exists, and `τ(y) ≤ T_W(y)`
  obtain ⟨hτ1, hτs, hτne⟩ := firstSplit_mem (c := swapPerm P) (D := displacement d) hs1 hne
  have hτT := hτs.trans hsT
  -- at the time `τ(y)` the play against `y` is running, so `y` stands on a cell
  have hpos : 1 ≤ ((y : ℕ) : ℤ) + displacement d (firstSplit (swapPerm P) (displacement d) y) := by
    rw [← hdisp _ hτT]
    exact one_le_add_displacement_playMove hT hτT
  -- the appointment rule
  exact ⟨hτ1, hτT, appointment hP d (x := ⟨y, hy1⟩) hy hpos hτne⟩

/-- The first consequence in the proof of Theorem 13(a): `W`'s debt is a single sequence, so at a
time `t` (the time `p + 1` of the paper), `W` has one debt `e = δ_t`, and at most two even starts,
`e` and `e - 2`, have their appointment there: every even start `y` with `τ(y) = t` is `e` or
`e - 2`. -/
theorem appointments_at_one_time (hP : ∀ p ∈ P, p + 1 ∉ P)
    (hd : ∀ h : List Bool, W h = .move (d (h.length + 1)) ∨ ∃ g, W h = .guess g)
    (hwin : ∀ x : ℕ+, WinsOn (swapPerm P) W x) {y : ℕ} (hy1 : 1 ≤ y) (hy : Even y) {t : ℕ}
    (ht : firstSplit (swapPerm P) (displacement d) y = t) :
    (y : ℤ) = debt d t ∨ (y : ℤ) = debt d t - 2 := by
  obtain ⟨-, -, -, h⟩ := firstSplit_spec hP hd hwin hy1 hy
  rw [ht] at h
  omega

/-- The second consequence in the proof of Theorem 13(a): if `y + 4 ≤ y'`, for even starts `y` and
`y'`, then the debt at `τ(y)` is at most `y + 2`, which is less than `y'`, while the debt at `τ(y')`
is at least `y'`. The debt never decreases (`debt_nonneg_even_monotone`), so `τ(y) < τ(y')`, and
`p(y) < p(y')`. -/
theorem appointments_in_order (hP : ∀ p ∈ P, p + 1 ∉ P)
    (hd : ∀ h : List Bool, W h = .move (d (h.length + 1)) ∨ ∃ g, W h = .guess g)
    (hwin : ∀ x : ℕ+, WinsOn (swapPerm P) W x) {y y' : ℕ} (hy1 : 1 ≤ y) (hy : Even y)
    (hy' : Even y') (hyy' : y + 4 ≤ y') :
    firstSplit (swapPerm P) (displacement d) y < firstSplit (swapPerm P) (displacement d) y' := by
  obtain ⟨-, -, -, h⟩ := firstSplit_spec hP hd hwin hy1 hy
  obtain ⟨-, -, -, h'⟩ := firstSplit_spec hP hd hwin (show 1 ≤ y' by omega) hy'
  by_contra hle
  push Not at hle
  have hmono := (debt_nonneg_even_monotone d).2.2.2 hle
  omega

end Appointments

/-- `⌈x/4⌉ = (x + 3)/4` for a natural number `x`, with the ceiling taken over `ℚ`, as in the
statements of Theorem 13(a) and Corollary 14. -/
theorem natCeil_div_four (x : ℕ) : ⌈(x : ℚ) / 4⌉₊ = (x + 3) / 4 := by
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℚ) < 4)]
    have h : x ≤ (x + 3) / 4 * 4 := by omega
    exact_mod_cast h
  · by_contra hlt
    push Not at hlt
    have h1 : (x : ℚ) / 4 ≤ ⌈(x : ℚ) / 4⌉₊ := Nat.le_ceil _
    have h2 : (x : ℚ) ≤ 4 * ⌈(x : ℚ) / 4⌉₊ := by linarith
    have h3 : x ≤ 4 * ⌈(x : ℚ) / 4⌉₊ := by exact_mod_cast h2
    omega

set_option linter.unusedVariables false in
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

Proof, as in the paper. Fix `W`, with its sequence of moves `d`. For every even start `y ≥ 2`, the
first time `τ(y)` at which the starts `y` and `y + 1` report differently along `W` exists, and
`T_W(y) ≥ τ(y)`, by the neighbour bound; by the appointment rule, `τ(y) = p(y) + 1` for some
`p(y) ∈ P`, and `W`'s debt at the time `τ(y)` is `y` or `y + 2` (`firstSplit_spec`). The moves of
`W` are fixed, so at each time it has one debt, the same whichever start the trolley has, and debt
never decreases: at the time `p + 1` at most two even starts have their appointment
(`appointments_at_one_time`), and `y + 4 ≤ y'` gives `p(y) < p(y')` (`appointments_in_order`). Now
let `x ≥ 4` be even. The `(x - 4)/2` even starts `y` with `2 ≤ y ≤ x - 4` all have `p(y) < p(x)`,
and at most two of them share a value (`Finset.card_le_mul_card_image`), so they use at least
`⌈(x - 4)/4⌉` elements of `P` below `p(x)`. Hence `p(x)` is at least the element number
`⌈(x - 4)/4⌉ + 1 = ⌈x/4⌉` of `P` (`Nat.count`, `Nat.nth_count`), and
`T_W(x) ≥ τ(x) = p(x) + 1 ≥ p_{⌈x/4⌉} + 1`. Winning fixed walks exist (`exists_winning_fixedWalk`).

The proof uses neither that the elements of `P` are odd nor that they are at least `5`, which
Theorem 13 assumes for part (b): part (a) needs only that `P` is infinite and that no two
consecutive integers lie in it (`not_succ_mem_of_gap`). The linter's unused-variable warning on
`hodd` and `h5` is therefore turned off for this declaration only; the statement is the
Challenge's.
-/
theorem fixed_walks_are_slow (P : Set ℕ) (hinf : P.Infinite) (hodd : ∀ p ∈ P, Odd p)
    (h5 : ∀ p ∈ P, 5 ≤ p) (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q)
    (W : Strategy) (hW : IsFixedWalk W) (hwin : ∀ x : ℕ+, WinsOn (swapPerm P) W x)
    (x : ℕ+) (hx : Even (x : ℕ)) (hx4 : 4 ≤ (x : ℕ)) :
    Nat.nth (· ∈ P) (⌈((x : ℕ) : ℚ) / 4⌉₊ - 1) + 1 ≤ retrievalTime (swapPerm P) W x := by
  classical
  have hP := not_succ_mem_of_gap hgap
  obtain ⟨d, hd⟩ := hW
  -- `τ(y)`, the first time at which `y` and `y + 1` report differently along `W`
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ, ∀ y : ℕ, firstSplit (swapPerm P) (displacement d) y = τ y :=
    ⟨_, fun _ => rfl⟩
  -- for `x`: `τ(x) ≤ T_W(x)` and `p(x) = τ(x) - 1 ∈ P`
  obtain ⟨hx1, hxT, hpx, -⟩ := firstSplit_spec hP hd hwin x.pos hx
  rw [hτ] at hx1 hxT hpx
  have hxT' : τ x ≤ retrievalTime (swapPerm P) W x := hxT
  -- the even starts `y = 2 i + 2` with `2 ≤ y ≤ x - 4` are the `i < k`, `k = (x - 4)/2`
  have hxk : 2 * (((x : ℕ) - 4) / 2) + 4 = (x : ℕ) := by
    have := Nat.even_iff.mp hx
    omega
  have hev : ∀ i : ℕ, Even (2 * i + 2) := fun i => by rw [Nat.even_add]; simp
  have hspec : ∀ i : ℕ, 1 ≤ τ (2 * i + 2) ∧ τ (2 * i + 2) - 1 ∈ P := by
    intro i
    obtain ⟨h1, -, h3, -⟩ := firstSplit_spec hP hd hwin (show 1 ≤ 2 * i + 2 by omega) (hev i)
    rw [hτ] at h1 h3
    exact ⟨h1, h3⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, ∀ i, f i = τ (2 * i + 2) - 1 := ⟨_, fun _ => rfl⟩
  -- they all have `p(y) < p(x)`, since `y + 4 ≤ x`
  have hsub : (Finset.range (((x : ℕ) - 4) / 2)).image f ⊆
      (Finset.range (τ x - 1)).filter (· ∈ P) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_range] at hi
    obtain ⟨hy1, hpy⟩ := hspec i
    have hlt := appointments_in_order hP hd hwin (show 1 ≤ 2 * i + 2 by omega) (y' := x)
      (hev i) hx (by omega)
    rw [hτ, hτ] at hlt
    rw [Finset.mem_filter, Finset.mem_range, hf]
    exact ⟨by omega, hpy⟩
  -- and at most two of them share a value: the even starts `e` and `e - 2`, `e` the common debt
  have hfib : ∀ b ∈ (Finset.range (((x : ℕ) - 4) / 2)).image f,
      ((Finset.range (((x : ℕ) - 4) / 2)).filter fun i => f i = b).card ≤ 2 := by
    intro b hb
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hb
    have hsub' : ((Finset.range (((x : ℕ) - 4) / 2)).filter fun i => f i = f i₀) ⊆
        {(debt d (τ (2 * i₀ + 2)) / 2 - 1).toNat, (debt d (τ (2 * i₀ + 2)) / 2 - 2).toNat} := by
      intro i hi
      rw [Finset.mem_filter, hf, hf] at hi
      obtain ⟨-, hfi⟩ := hi
      have hτi : firstSplit (swapPerm P) (displacement d) ((2 * i + 2 : ℕ) : ℤ) =
          τ (2 * i₀ + 2) := by
        rw [hτ]
        have := (hspec i).1
        have := (hspec i₀).1
        omega
      have h := appointments_at_one_time hP hd hwin (show 1 ≤ 2 * i + 2 by omega) (hev i) hτi
      rw [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub').trans Finset.card_le_two
  have hcard := Finset.card_le_mul_card_image (Finset.range (((x : ℕ) - 4) / 2)) 2 hfib
  rw [Finset.card_range] at hcard
  -- so they use at least `⌈(x - 4)/4⌉` elements of `P` below `p(x)`
  have hcount : ((Finset.range (((x : ℕ) - 4) / 2)).image f).card ≤
      Nat.count (· ∈ P) (τ x - 1) := by
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_le_card hsub
  -- hence `p(x)` is at least the element number `⌈(x - 4)/4⌉ + 1 = ⌈x/4⌉` of `P`
  have hidx : ⌈((x : ℕ) : ℚ) / 4⌉₊ - 1 ≤ Nat.count (· ∈ P) (τ x - 1) := by
    rw [natCeil_div_four]
    omega
  have hnth : Nat.nth (· ∈ P) (⌈((x : ℕ) : ℚ) / 4⌉₊ - 1) ≤ τ x - 1 :=
    calc Nat.nth (· ∈ P) (⌈((x : ℕ) : ℚ) / 4⌉₊ - 1)
        ≤ Nat.nth (· ∈ P) (Nat.count (· ∈ P) (τ x - 1)) := (Nat.nth_le_nth hinf).mpr hidx
      _ = τ x - 1 := Nat.nth_count hpx
  -- and `T_W(x) ≥ τ(x) = p(x) + 1`
  omega

/-! ## Theorem 13(b): the adaptive strategy `H` -/

/-! ### The play of `H` -/

section PlayOfH

variable {c : Equiv.Perm ℕ+} {x : ℕ+}

/-- When the strategy `H` of Theorem 13(b) moves on a history `h`, it makes the move
`hoverThenMarchMove h`. -/
theorem hoverThenMarch_move {h : List Bool} {d : ℤˣ} (hσ : hoverThenMarch c h = .move d) :
    d = hoverThenMarchMove h := by
  dsimp only [hoverThenMarch] at hσ
  by_cases hS : ∃ z, consistentStartsOfHistory c (hoverThenMarchDisp h) h = {z}
  · rw [dite_eq_left hS] at hσ
    cases hσ
  · rw [dite_eq_right hS] at hσ
    exact (Action.move.inj hσ).symm

/-- The bridge between Section 4 and the strategy `H` of Theorem 13(b): along a play of `H` running
at the stage `t` with the history `h`, the moves of `H` on the prefixes of `h` (`historyMove`) are
`hoverThenMarchMove (h.take (s - 1))`, for `1 ≤ s ≤ t`. On every proper prefix of the history the
play went on, so `H` moved there, and `H` moves by `hoverThenMarchMove`. -/
theorem historyMove_hoverThenMarch {t : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c (hoverThenMarch c) x t = .running D h) {s : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    historyMove (hoverThenMarch c) h s = hoverThenMarchMove (h.take (s - 1)) := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  -- the play was running at the stage `s + 1`, after a move made at the stage `s` on `h.take s`
  obtain ⟨D', hD'⟩ := play_running_take hplay hst
  obtain ⟨D₀, h₀, d, hm, hσ, -, -, -⟩ := play_succ_eq_running hD'
  obtain ⟨D'', hD''⟩ := play_running_take hplay (show s ≤ t by omega)
  obtain ⟨-, rfl⟩ := PlayState.running.inj (hD''.symm.trans hm)
  simp only [historyMove, Nat.add_sub_cancel, hσ]
  exact hoverThenMarch_move hσ

/-- Along the history `h` of a play of `H` running at the stage `t`, the displacement of the moves
of `H` on the prefixes of `h` is `hoverThenMarchDisp h`, at every time `s ≤ t`. -/
theorem displacement_historyMove_hoverThenMarch {t : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c (hoverThenMarch c) x t = .running D h) {s : ℕ} (hst : s ≤ t) :
    displacement (historyMove (hoverThenMarch c) h) s = hoverThenMarchDisp h s := by
  induction s with
  | zero => simp [displacement_zero, hoverThenMarchDisp]
  | succ s ih =>
    rw [displacement_succ, ih (by omega), historyMove_hoverThenMarch hplay (by omega) hst,
      Nat.add_sub_cancel]
    simp only [hoverThenMarchDisp, Finset.sum_range_succ]

/-- `S_t` is Bob's information, for the strategy `H` of Theorem 13(b) ("it guesses at the first
time the consistent-start set is a singleton"): along a play of `H` against `x` running at the stage
`t` with the history `h`, the play's displacements are `hoverThenMarchDisp h` through the time `t`,
and the play's consistent-start set `S_t` (Definition 3) is the set that `H` computes from `h`,
`consistentStartsOfHistory c (hoverThenMarchDisp h) h`: Section 4's
`consistentStarts_eq_consistentStartsOfHistory`, through the bridge `historyMove_hoverThenMarch`. -/
theorem hoverThenMarch_consistentStarts {t : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c (hoverThenMarch c) x t = .running D h) :
    (∀ s, s ≤ t → displacement (playMove c (hoverThenMarch c) x) s = hoverThenMarchDisp h s) ∧
    consistentStarts c (displacement (playMove c (hoverThenMarch c) x))
        (fun s => report c (x + displacement (playMove c (hoverThenMarch c) x) s) s) t =
      consistentStartsOfHistory c (hoverThenMarchDisp h) h := by
  obtain ⟨hdisp, hS⟩ :=
    consistentStarts_eq_consistentStartsOfHistory c (hoverThenMarch c) x t hplay
  have hlen := play_running_length hplay
  -- along the history, the moves of `H` are `hoverThenMarchMove` on the prefixes (the bridge)
  have hH : ∀ s, s ≤ t → displacement (historyMove (hoverThenMarch c) h) s =
      hoverThenMarchDisp h s := fun s hst => displacement_historyMove_hoverThenMarch hplay hst
  refine ⟨fun s hst => (hdisp s hst).trans (hH s hst), ?_⟩
  rw [hS]
  unfold consistentStartsOfHistory
  rw [hlen]
  exact consistentStarts_congr fun s _ hst => ⟨hH s hst, rfl⟩

/-- The step of `H` at a running stage: let the play of `H` against `x` be running at the stage `t`
with the history `h`, and let `S_t` be its consistent-start set. If `S_t` is a singleton, `H`
guesses there and retrieves the trolley, by the win condition of Section 4
(`consistentStarts_singleton_retrieves`); otherwise `H` moves by `hoverThenMarchMove h`. -/
theorem hoverThenMarch_step {t : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c (hoverThenMarch c) x t = .running D h) :
    ((∃ z, consistentStarts c (displacement (playMove c (hoverThenMarch c) x))
        (fun s => report c (x + displacement (playMove c (hoverThenMarch c) x) s) s) t = {z}) →
      (∃ g, hoverThenMarch c h = .guess g) ∧ play c (hoverThenMarch c) x (t + 1) = .won) ∧
    ((¬ ∃ z, consistentStarts c (displacement (playMove c (hoverThenMarch c) x))
        (fun s => report c (x + displacement (playMove c (hoverThenMarch c) x) s) s) t = {z}) →
      hoverThenMarch c h = .move (hoverThenMarchMove h)) := by
  obtain ⟨hdisp, hS⟩ := hoverThenMarch_consistentStarts hplay
  have hlen := play_running_length hplay
  refine ⟨fun ⟨z, hz⟩ => ?_, fun hnot => ?_⟩
  · -- `S_t = {z}`: `H` guesses the cell `z + D_t`, and it is right
    have hS' : ∃ z', consistentStartsOfHistory c (hoverThenMarchDisp h) h = {z'} :=
      ⟨z, hS.symm.trans hz⟩
    have hchoose : Classical.choose hS' = z :=
      Set.singleton_eq_singleton_iff.mp ((Classical.choose_spec hS').symm.trans (hS.symm.trans hz))
    have hguess : hoverThenMarch c h =
        .guess (((z : ℤ) + displacement (playMove c (hoverThenMarch c) x) t).toNat.toPNat') := by
      dsimp only [hoverThenMarch]
      rw [dite_eq_left hS', hchoose, hlen, ← hdisp t le_rfl]
    obtain ⟨-, hpos, hwin⟩ :=
      consistentStarts_singleton_retrieves c (hoverThenMarch c) x t hplay z hz
    refine ⟨⟨_, hguess⟩, hwin _ ?_ hguess⟩
    have h0 : 0 < ((z : ℤ) + displacement (playMove c (hoverThenMarch c) x) t).toNat := by omega
    rw [PNat.toPNat'_coe h0]
    omega
  · -- otherwise `H` moves
    rw [hS] at hnot
    dsimp only [hoverThenMarch]
    rw [dite_eq_right hnot]

end PlayOfH

/-! ### Hovering -/

/-- The moves that `H` makes against a start whose first "Yes", while `H` hovers, comes at the time
`F`: through the time `F` it hovers, right at odd times and left at even times (the move at the
time `s` is made on the history of the stage `s - 1`, whose length is even when `s` is odd), and
from then on it steps right. `displacement` never reads the value at `0`. -/
def hoverMarchMove (F : ℕ) (s : ℕ) : ℤˣ :=
  if F < s ∨ Even (s - 1) then 1 else -1

/-- The displacement of `hoverMarchMove F` at the time `s`: `s % 2` while `H` hovers, through the
time `F` (`1` at odd times and `0` at even times), and `F % 2 + (s - F)` from then on. -/
theorem displacement_hoverMarchMove (F s : ℕ) :
    displacement (hoverMarchMove F) s =
      if s ≤ F then ((s % 2 : ℕ) : ℤ) else ((F % 2 : ℕ) : ℤ) + ((s - F : ℕ) : ℤ) := by
  induction s with
  | zero => simp [displacement_zero]
  | succ s ih =>
    rw [displacement_succ, ih]
    unfold hoverMarchMove
    simp only [Nat.add_sub_cancel, Nat.even_iff]
    split_ifs <;> simp only [Units.val_one, Units.val_neg] <;> omega

/-- The displacement of `hoverMarchMove F` is never negative, so no start reaches the cliff. -/
theorem displacement_hoverMarchMove_nonneg (F s : ℕ) : 0 ≤ displacement (hoverMarchMove F) s := by
  rw [displacement_hoverMarchMove]
  split_ifs <;> omega

/-- `F(z)` in the proof of Theorem 13(b): the first time that is either even and larger than
`c(z)`, or odd and larger than `c(z + 1)`. While `H` hovers, a start `z` reads the cell `z` at even
times and the cell `z + 1` at odd times, so this is the first time at which `z` reports "Yes"
(`report_hover`). -/
noncomputable def firstHoverYes (c : Equiv.Perm ℕ+) (z : ℕ+) : ℕ :=
  sInf {s | (Even s ∧ (c z : ℕ) < s) ∨ (Odd s ∧ (c (z + 1) : ℕ) < s)}

/-- *Hovering*, in the proof of Theorem 13(b): while `H` hovers, its displacement at the time `s` is
`s % 2`, `1` at odd times and `0` at even times, so a start `z` reads the cell `z + 1` at odd times
and the cell `z` at even times. It reports "Yes" at the time `s` exactly when `s` is even and larger
than `c(z)`, or odd and larger than `c(z + 1)`. -/
theorem report_hover (c : Equiv.Perm ℕ+) (z : ℕ+) (s : ℕ) :
    report c ((z : ℤ) + ((s % 2 : ℕ) : ℤ)) s = true ↔
      (Even s ∧ (c z : ℕ) < s) ∨ (Odd s ∧ (c (z + 1) : ℕ) < s) := by
  rcases Nat.even_or_odd s with hs | hs
  · have h0 : s % 2 = 0 := Nat.even_iff.mp hs
    rw [h0, Nat.cast_zero, add_zero, report_coe, decide_eq_true_eq]
    simp [hs, Nat.not_odd_iff_even.mpr hs]
  · have h1 : s % 2 = 1 := Nat.odd_iff.mp hs
    have hcell : (z : ℤ) + ((s % 2 : ℕ) : ℤ) = ((z + 1 : ℕ+) : ℤ) := by
      rw [h1]
      push_cast
      ring
    rw [hcell, report_coe, decide_eq_true_eq]
    simp [hs, Nat.not_even_iff_odd.mpr hs]

/-- `F(z)` exists (the even times larger than `c(z)` include `2 c(z) + 2`): it is a time at which
`z` reports "Yes" while `H` hovers, no earlier time is, and `F(z) ≥ 2`. -/
theorem firstHoverYes_spec (c : Equiv.Perm ℕ+) (z : ℕ+) :
    ((Even (firstHoverYes c z) ∧ (c z : ℕ) < firstHoverYes c z) ∨
      (Odd (firstHoverYes c z) ∧ (c (z + 1) : ℕ) < firstHoverYes c z)) ∧
    (∀ s < firstHoverYes c z, ¬ ((Even s ∧ (c z : ℕ) < s) ∨ (Odd s ∧ (c (z + 1) : ℕ) < s))) ∧
    2 ≤ firstHoverYes c z := by
  have hne : {s | (Even s ∧ (c z : ℕ) < s) ∨ (Odd s ∧ (c (z + 1) : ℕ) < s)}.Nonempty :=
    ⟨2 * (c z : ℕ) + 2, Or.inl ⟨⟨(c z : ℕ) + 1, by ring⟩, by omega⟩⟩
  have hmem : (Even (firstHoverYes c z) ∧ (c z : ℕ) < firstHoverYes c z) ∨
      (Odd (firstHoverYes c z) ∧ (c (z + 1) : ℕ) < firstHoverYes c z) := Nat.sInf_mem hne
  refine ⟨hmem, fun s hs => Nat.notMem_of_lt_sInf hs, ?_⟩
  have h1 := (c z).pos
  have h2 := (c (z + 1)).pos
  rcases hmem with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- The consistent-start set at the time `t` of the play of `H` against `x`, as the proof of
Theorem 13(b) computes it: Definition 3 for the displacement of `hoverMarchMove (F x)`, which the
play follows while it runs (`hoverThenMarch_play`), with the reports of `x` under it. -/
def hoverMarchStarts (c : Equiv.Perm ℕ+) (x : ℕ+) (t : ℕ) : Set ℕ+ :=
  consistentStarts c (displacement (hoverMarchMove (firstHoverYes c x)))
    (fun s => report c (x + displacement (hoverMarchMove (firstHoverYes c x)) s) s) t

/-- The true start is consistent at every time: `x` reproduces its own reports, and stays on the
track, since the displacement of `hoverMarchMove (F x)` is never negative. -/
theorem self_mem_hoverMarchStarts (c : Equiv.Perm ℕ+) (x : ℕ+) (t : ℕ) :
    x ∈ hoverMarchStarts c x t := fun s _ _ =>
  ⟨by have := displacement_hoverMarchMove_nonneg (firstHoverYes c x) s; have := x.pos; omega, rfl⟩

/-- The play of `H` against `x` follows the moves `hoverMarchMove (F x)` as long as its
consistent-start set is not a singleton: if `hoverMarchStarts c x s` is not a singleton for any
`s < T`, then for every `t ≤ T` the play is running at the stage `t`, with the displacement of
`hoverMarchMove (F x)` at every time `s ≤ t`. At each stage `t < T` the set that `H` computes is the
play's `S_t` (`hoverThenMarch_step`), which is not a singleton, so `H` moves; the history contains a
"Yes" exactly when `F(x) ≤ t`, since `x` reports "No" before `F(x)` and "Yes" at `F(x)` while `H`
hovers (`report_hover`), so `H` makes the move `hoverMarchMove (F x) (t + 1)`; and the displacement
stays non-negative, so the trolley does not reach the cliff. -/
theorem hoverThenMarch_play (c : Equiv.Perm ℕ+) (x : ℕ+) {T : ℕ}
    (hT : ∀ s < T, ¬ ∃ z, hoverMarchStarts c x s = {z}) :
    ∀ t ≤ T, ∃ h, play c (hoverThenMarch c) x t =
        .running (displacement (hoverMarchMove (firstHoverYes c x)) t) h ∧
      ∀ s ≤ t, displacement (playMove c (hoverThenMarch c) x) s =
        displacement (hoverMarchMove (firstHoverYes c x)) s := by
  obtain ⟨hF1, hF2, hF3⟩ := firstHoverYes_spec c x
  -- while `H` hovers, `x` reports Yes at `s` exactly when `F(x)`'s condition holds at `s`
  have hhover : ∀ s ≤ firstHoverYes c x,
      report c (x + displacement (hoverMarchMove (firstHoverYes c x)) s) s = true ↔
        (Even s ∧ (c x : ℕ) < s) ∨ (Odd s ∧ (c (x + 1) : ℕ) < s) := by
    intro s hs
    rw [displacement_hoverMarchMove, ite_eq_left hs]
    exact report_hover c x s
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨[], by rw [displacement_zero, play_zero], fun s hs => ?_⟩
    obtain rfl : s = 0 := by omega
    rw [displacement_zero, displacement_zero]
  | succ t ih =>
    intro ht
    obtain ⟨h, hplay, hdisp⟩ := ih (by omega)
    have hlen := play_running_length hplay
    -- the play's `S_t` is `hoverMarchStarts c x t`, which is not a singleton: `H` moves
    have hS : consistentStarts c (displacement (playMove c (hoverThenMarch c) x))
        (fun s => report c (x + displacement (playMove c (hoverThenMarch c) x) s) s) t =
        hoverMarchStarts c x t :=
      consistentStarts_congr fun s _ hst => ⟨hdisp s hst, by simp only [hdisp s hst]⟩
    have hmove := (hoverThenMarch_step hplay).2 (by rw [hS]; exact hT t (by omega))
    -- the history records the reports of `x`, whose first Yes comes at `F(x)`
    have hrep : ∀ s, 1 ≤ s → s ≤ t → h.getD (s - 1) false =
        report c (x + displacement (hoverMarchMove (firstHoverYes c x)) s) s := by
      intro s hs hst
      rw [play_running_getD hplay hs hst, hdisp s hst]
    have hyes : true ∈ h ↔ firstHoverYes c x ≤ t := by
      constructor
      · intro hmem
        obtain ⟨i, hi, hhi⟩ := List.mem_iff_getElem.mp hmem
        by_contra hlt
        push Not at hlt
        have h1 := hrep (i + 1) (by omega) (by omega)
        rw [Nat.add_sub_cancel, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          Option.getD_some, hhi] at h1
        exact hF2 (i + 1) (by omega) ((hhover (i + 1) (by omega)).mp h1.symm)
      · intro hFt
        have h1 := hrep (firstHoverYes c x) (by omega) hFt
        rw [(hhover _ le_rfl).mpr hF1] at h1
        have hi : firstHoverYes c x - 1 < h.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1
        rw [← h1]
        exact List.getElem_mem hi
    -- so `H` makes the move `hoverMarchMove (F x) (t + 1)`
    have hd : hoverThenMarchMove h = hoverMarchMove (firstHoverYes c x) (t + 1) := by
      unfold hoverThenMarchMove hoverMarchMove
      simp only [hyes, hlen, Nat.add_sub_cancel, Nat.lt_add_one_iff]
    -- and the trolley does not reach the cliff
    have hDs := displacement_succ (hoverMarchMove (firstHoverYes c x)) t
    have hnn := displacement_hoverMarchMove_nonneg (firstHoverYes c x) (t + 1)
    have hne : ¬ ((x : ℤ) + displacement (hoverMarchMove (firstHoverYes c x)) (t + 1) = 0) := by
      have := x.pos
      omega
    have hplay' : play c (hoverThenMarch c) x (t + 1) =
        .running (displacement (hoverMarchMove (firstHoverYes c x)) (t + 1))
          (h ++ [report c (x + displacement (hoverMarchMove (firstHoverYes c x)) (t + 1))
            (t + 1)]) := by
      rw [play_succ, hplay]
      simp only [step, hmove, hd, ← hDs, hne, ↓reduceIte, hlen]
    refine ⟨_, hplay', fun s hs => ?_⟩
    rcases Nat.lt_or_ge s (t + 1) with hlt | hge
    · exact hdisp s (by omega)
    · obtain rfl : s = t + 1 := by omega
      exact displacement_playMove hplay'

/-- If the consistent-start set of the play of `H` against `x` is first a singleton at the time
`T` (`hoverMarchStarts c x s` is not a singleton for `s < T`, and `hoverMarchStarts c x T` is),
then `H` wins on `x`, and `T_H(x) = T`: the play follows `hoverMarchMove (F x)` up to the stage `T`
(`hoverThenMarch_play`), where `H` guesses, and is right (`hoverThenMarch_step`). -/
theorem hoverThenMarch_wins_at (c : Equiv.Perm ℕ+) (x : ℕ+) {T : ℕ}
    (hT : ∀ s < T, ¬ ∃ z, hoverMarchStarts c x s = {z})
    (hS : ∃ z, hoverMarchStarts c x T = {z}) :
    WinsOn c (hoverThenMarch c) x ∧ retrievalTime c (hoverThenMarch c) x = T := by
  obtain ⟨h, hplay, hdisp⟩ := hoverThenMarch_play c x hT T le_rfl
  have hS' : consistentStarts c (displacement (playMove c (hoverThenMarch c) x))
      (fun s => report c (x + displacement (playMove c (hoverThenMarch c) x) s) s) T =
      hoverMarchStarts c x T :=
    consistentStarts_congr fun s _ hst => ⟨hdisp s hst, by simp only [hdisp s hst]⟩
  obtain ⟨⟨g, hg⟩, hwon⟩ := (hoverThenMarch_step hplay).1 (by rw [hS']; exact hS)
  exact ⟨⟨T + 1, hwon⟩, retrievalTime_eq_of_guess hplay hg⟩

/-- *Hovering*, in the proof of Theorem 13(b): through the trolley's first "Yes", at the time
`F(x)`, `H` hovers, so the starts consistent at a time `t < F(x)` are those with `F(z) > t`, which
said "No" so far, as `x` did; and at the time `F(x)` the starts still consistent are exactly those
`z` with `F(z) = F(x)`: a start with `F(z) < F(x)` said "Yes" too early, and one with `F(z) > F(x)`
says "No" now. -/
theorem hoverMarchStarts_hover (c : Equiv.Perm ℕ+) (x : ℕ+) :
    (∀ t < firstHoverYes c x, hoverMarchStarts c x t = {z | t < firstHoverYes c z}) ∧
    hoverMarchStarts c x (firstHoverYes c x) = {z | firstHoverYes c z = firstHoverYes c x} := by
  obtain ⟨hx1, hx2, hx3⟩ := firstHoverYes_spec c x
  -- through `F(x)`, a start `z` reports Yes at `s` exactly when `F(z)`'s condition holds at `s`
  have hrep : ∀ z : ℕ+, ∀ s ≤ firstHoverYes c x,
      report c (z + displacement (hoverMarchMove (firstHoverYes c x)) s) s = true ↔
        (Even s ∧ (c z : ℕ) < s) ∨ (Odd s ∧ (c (z + 1) : ℕ) < s) := by
    intro z s hs
    rw [displacement_hoverMarchMove, ite_eq_left hs]
    exact report_hover c z s
  -- so, for `t ≤ F(x)`, `z ∈ S_t` when its condition agrees with `x`'s at every time `1 ≤ s ≤ t`
  have hmem : ∀ t ≤ firstHoverYes c x, ∀ z : ℕ+, z ∈ hoverMarchStarts c x t ↔
      ∀ s, 1 ≤ s → s ≤ t → (((Even s ∧ (c z : ℕ) < s) ∨ (Odd s ∧ (c (z + 1) : ℕ) < s)) ↔
        ((Even s ∧ (c x : ℕ) < s) ∨ (Odd s ∧ (c (x + 1) : ℕ) < s))) := by
    intro t ht z
    constructor
    · intro hz s hs hst
      rw [← hrep z s (hst.trans ht), ← hrep x s (hst.trans ht), (hz s hs hst).2]
    · intro hz s hs hst
      refine ⟨?_, ?_⟩
      · have := displacement_hoverMarchMove_nonneg (firstHoverYes c x) s
        have := z.pos
        omega
      · exact Bool.eq_iff_iff.mpr ((hrep z s (hst.trans ht)).trans
          ((hz s hs hst).trans (hrep x s (hst.trans ht)).symm))
  refine ⟨fun t ht => ?_, ?_⟩
  · ext z
    rw [hmem t ht.le z, Set.mem_ofPred_eq]
    obtain ⟨hz1, hz2, hz3⟩ := firstHoverYes_spec c z
    constructor
    · intro h
      by_contra hle
      push Not at hle
      -- at the time `F(z) ≤ t` the start `z` says Yes, while `x` says No
      exact hx2 _ (by omega) ((h _ (by omega) hle).mp hz1)
    · intro hlt s hs hst
      exact ⟨fun h => absurd h (hz2 s (by omega)), fun h => absurd h (hx2 s (by omega))⟩
  · ext z
    rw [hmem _ le_rfl z, Set.mem_ofPred_eq]
    obtain ⟨hz1, hz2, hz3⟩ := firstHoverYes_spec c z
    constructor
    · intro h
      apply le_antisymm
      · exact Nat.sInf_le ((h _ (by omega) le_rfl).mpr hx1)
      · by_contra hlt
        push Not at hlt
        exact hx2 _ hlt ((h _ (by omega) hlt.le).mp hz1)
    · intro heq s hs hst
      rcases Nat.lt_or_ge s (firstHoverYes c x) with hlt | hge
      · exact ⟨fun h => absurd h (hz2 s (by omega)), fun h => absurd h (hx2 s hlt)⟩
      · obtain rfl : s = firstHoverYes c x := by omega
        exact ⟨fun _ => hx1, fun _ => heq ▸ hz1⟩

/-- *Hovering*, in the proof of Theorem 13(b), on `c_P`: a start `z` first reports "Yes" at a time
`F(z) ≥ z`. At that time the label of the cell it reads, `z` or `z + 1`, is below the time
(`firstHoverYes_spec`), and these cells carry labels at least `z - 1`, since `c_P` moves every label
by at most one cell (`swapPerm_bounds`). -/
theorem le_firstHoverYes {P : Set ℕ} (hP : ∀ p ∈ P, p + 1 ∉ P) (z : ℕ+) :
    (z : ℕ) ≤ firstHoverYes (swapPerm P) z := by
  obtain ⟨h1, -, -⟩ := firstHoverYes_spec (swapPerm P) z
  have h2 := (swapPerm_bounds hP z).1
  have h3 := (swapPerm_bounds hP (z + 1)).1
  rw [PNat.add_coe, PNat.one_coe] at h3
  rcases h1 with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- Until the trolley first says "Yes", `H` does not guess (*Hovering*, in the proof of
Theorem 13(b)): at a time `t < F(x)`, at which the trolley has said only "No", every start `z > t`
is still consistent, since its cells carry labels at least `z - 1 ≥ t` (`le_firstHoverYes`), so it
has said only "No" too (`hoverMarchStarts_hover`). So the consistent-start set contains `x` and the
start `x + t + 1`, and is not a singleton. -/
theorem hoverMarchStarts_before_first_yes {P : Set ℕ} (hP : ∀ p ∈ P, p + 1 ∉ P) (x : ℕ+) {t : ℕ}
    (ht : t < firstHoverYes (swapPerm P) x) :
    (∀ z : ℕ+, t + 1 ≤ (z : ℕ) → z ∈ hoverMarchStarts (swapPerm P) x t) ∧
      ¬ ∃ w, hoverMarchStarts (swapPerm P) x t = {w} := by
  have hS := (hoverMarchStarts_hover (swapPerm P) x).1 t ht
  have hfar : ∀ z : ℕ+, t + 1 ≤ (z : ℕ) → z ∈ hoverMarchStarts (swapPerm P) x t := by
    intro z hz
    rw [hS, Set.mem_ofPred_eq]
    have := le_firstHoverYes hP z
    omega
  refine ⟨hfar, fun ⟨w, hw⟩ => ?_⟩
  have hx := self_mem_hoverMarchStarts (swapPerm P) x t
  have hz := hfar (x + t.succPNat) (by rw [PNat.add_coe, Nat.succPNat_coe]; omega)
  rw [hw, Set.mem_singleton_iff] at hx hz
  have h := congrArg (fun n : ℕ+ => (n : ℕ)) (hz.trans hx.symm)
  simp only [PNat.add_coe, Nat.succPNat_coe] at h
  omega

/-! ### The classes, on `c_P` -/

section Classes

variable {P : Set ℕ}

/-- The first sentence of *Classes of equal `F`* in the proof of Theorem 13(b): the hypotheses on
`P` make the cells `1, …, 4` fixed, and, for every `p ∈ P`, the cells `p - 2`, `p - 1`, `p + 2` and
`p + 3` as well. A cell `n` is fixed when `n ∉ P` and `n - 1 ∉ P` (`swapPerm_of_fixed`). -/
theorem swapPerm_fixed_cells (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) :
    (∀ n : ℕ+, (n : ℕ) ≤ 4 → (swapPerm P n : ℕ) = n) ∧
    ∀ p ∈ P, ∀ n : ℕ+, ((n : ℕ) = p - 2 ∨ (n : ℕ) = p - 1 ∨ (n : ℕ) = p + 2 ∨ (n : ℕ) = p + 3) →
      (swapPerm P n : ℕ) = n := by
  have hP := not_succ_mem_of_gap hgap
  refine ⟨fun n hn => ?_, fun p hp n hn => ?_⟩
  · have := n.pos
    exact swapPerm_of_fixed hP (fun h => by have := h5 _ h; omega)
      (fun h => by have := h5 _ h; omega)
  · have hp5 := h5 p hp
    have hnear : ∀ q ∈ P, q = p ∨ q + 4 ≤ p ∨ p + 4 ≤ q := fun q hq => by
      rcases Nat.lt_trichotomy q p with h | h | h
      · exact Or.inr (Or.inl (hgap _ hq _ hp h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (hgap _ hp _ hq h))
    exact swapPerm_of_fixed hP (fun h => by have := hnear _ h; omega)
      (fun h => by have := hnear _ h; omega)

/-- The columns of the table of the proof of Theorem 13(b), for any permutation `c`: `F(z)` is the
smaller of the next even time above `c(z)`, which is `c(z) + 2 - c(z) % 2`, and the next odd time
above `c(z + 1)`, which is `c(z + 1) + 1 + c(z + 1) % 2`. -/
theorem firstHoverYes_eq_min (c : Equiv.Perm ℕ+) (z : ℕ+) :
    firstHoverYes c z =
      min ((c z : ℕ) + 2 - (c z : ℕ) % 2) ((c (z + 1) : ℕ) + 1 + (c (z + 1) : ℕ) % 2) := by
  obtain ⟨h1, h2, -⟩ := firstHoverYes_spec c z
  apply le_antisymm
  · -- the smaller of the two is such a time
    by_contra hlt
    push Not at hlt
    have h := h2 _ hlt
    rw [Nat.even_iff, Nat.odd_iff] at h
    omega
  · rw [Nat.even_iff, Nat.odd_iff] at h1
    omega

/-- A row of the table of the proof of Theorem 13(b), for the start `z`, with the table's columns:
the labels `a = c(z)` and `b = c(z + 1)`, the next even time `e` above `a`, the next odd time `o`
above `b`, and `F(z) = v`. -/
def TableRow (c : Equiv.Perm ℕ+) (z : ℕ+) (a b e o v : ℕ) : Prop :=
  (c z : ℕ) = a ∧ (c (z + 1) : ℕ) = b ∧ a + 2 - a % 2 = e ∧ b + 1 + b % 2 = o ∧
    firstHoverYes c z = v

/-- A row of the table from its two labels and the arithmetic of its next columns: `F(z)` is the
smaller of the two next times (`firstHoverYes_eq_min`). -/
theorem tableRow_of_labels {c : Equiv.Perm ℕ+} {z : ℕ+} {a b e o v : ℕ} (ha : (c z : ℕ) = a)
    (hb : (c (z + 1) : ℕ) = b) (he : a + 2 - a % 2 = e) (ho : b + 1 + b % 2 = o)
    (hv : min e o = v) : TableRow c z a b e o v :=
  ⟨ha, hb, he, ho, by rw [firstHoverYes_eq_min, ha, hb, he, ho, hv]⟩

/-- The last column of a row of the table is `F(z)`. -/
theorem TableRow.firstHoverYes_eq {c : Equiv.Perm ℕ+} {z : ℕ+} {a b e o v : ℕ}
    (h : TableRow c z a b e o v) : firstHoverYes c z = v :=
  h.2.2.2.2

/-- The row `p - 1` of the table of the proof of Theorem 13(b): the cell `p - 1` is fixed, and the
label of the cell `p` is `p + 1`. -/
theorem tableRow_pred (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {p : ℕ} (hp : p ∈ P) {z : ℕ+}
    (hz : (z : ℕ) = p - 1) :
    TableRow (swapPerm P) z (p - 1) (p + 1) (p + 1) (p + 2) (p + 1) := by
  have hp5 := h5 p hp
  have hpo := Nat.odd_iff.mp (hodd p hp)
  have hz1 : ((z + 1 : ℕ+) : ℕ) = p := by rw [PNat.add_coe, PNat.one_coe]; omega
  refine tableRow_of_labels ?_ ?_ (by omega) (by omega) (by omega)
  · rw [(swapPerm_fixed_cells h5 hgap).2 p hp z (by omega), hz]
  · rw [swapPerm_of_mem (not_succ_mem_of_gap hgap) (n := z + 1) (by rw [hz1]; exact hp), hz1]

/-- The row `p` of the table of the proof of Theorem 13(b): the cells `p` and `p + 1` carry the
labels `p + 1` and `p`. -/
theorem tableRow_swap (hodd : ∀ p ∈ P, Odd p) (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q)
    {p : ℕ} (hp : p ∈ P) {z : ℕ+} (hz : (z : ℕ) = p) :
    TableRow (swapPerm P) z (p + 1) p (p + 3) (p + 2) (p + 2) := by
  have hpo := Nat.odd_iff.mp (hodd p hp)
  have hP := not_succ_mem_of_gap hgap
  have hz1 : ((z + 1 : ℕ+) : ℕ) = p + 1 := by rw [PNat.add_coe, PNat.one_coe, hz]
  refine tableRow_of_labels ?_ ?_ (by omega) (by omega) (by omega)
  · rw [swapPerm_of_mem hP (by rw [hz]; exact hp), hz]
  · rw [swapPerm_of_pred_mem hP (n := z + 1) (by rw [hz1, Nat.add_sub_cancel]; exact hp)
      (by rw [hz1]; omega), hz1, Nat.add_sub_cancel]

/-- The row `p + 1` of the table of the proof of Theorem 13(b): the label of the cell `p + 1` is
`p`, and the cell `p + 2` is fixed. -/
theorem tableRow_succ (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {p : ℕ} (hp : p ∈ P) {z : ℕ+}
    (hz : (z : ℕ) = p + 1) :
    TableRow (swapPerm P) z p (p + 2) (p + 1) (p + 4) (p + 1) := by
  have hp5 := h5 p hp
  have hpo := Nat.odd_iff.mp (hodd p hp)
  have hz1 : ((z + 1 : ℕ+) : ℕ) = p + 2 := by rw [PNat.add_coe, PNat.one_coe, hz]
  refine tableRow_of_labels ?_ ?_ (by omega) (by omega) (by omega)
  · rw [swapPerm_of_pred_mem (not_succ_mem_of_gap hgap) (by rw [hz, Nat.add_sub_cancel]; exact hp)
      (by rw [hz]; omega), hz, Nat.add_sub_cancel]
  · rw [(swapPerm_fixed_cells h5 hgap).2 p hp (z + 1) (by omega), hz1]

/-- The row `p + 2` of the table of the proof of Theorem 13(b): the cells `p + 2` and `p + 3` are
fixed. -/
theorem tableRow_add_two (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {p : ℕ} (hp : p ∈ P) {z : ℕ+}
    (hz : (z : ℕ) = p + 2) :
    TableRow (swapPerm P) z (p + 2) (p + 3) (p + 3) (p + 4) (p + 3) := by
  have hp5 := h5 p hp
  have hpo := Nat.odd_iff.mp (hodd p hp)
  have hz1 : ((z + 1 : ℕ+) : ℕ) = p + 3 := by rw [PNat.add_coe, PNat.one_coe, hz]
  refine tableRow_of_labels ?_ ?_ (by omega) (by omega) (by omega)
  · rw [(swapPerm_fixed_cells h5 hgap).2 p hp z (by omega), hz]
  · rw [(swapPerm_fixed_cells h5 hgap).2 p hp (z + 1) (by omega), hz1]

/-- The row of the table of the proof of Theorem 13(b) for an odd start `z` whose cells `z` and
`z + 1` are both fixed. -/
theorem tableRow_odd {c : Equiv.Perm ℕ+} {z : ℕ+} (hz : ¬ Even (z : ℕ)) (h1 : (c z : ℕ) = z)
    (h2 : (c (z + 1) : ℕ) = (z : ℕ) + 1) :
    TableRow c z z ((z : ℕ) + 1) ((z : ℕ) + 1) ((z : ℕ) + 2) ((z : ℕ) + 1) := by
  rw [Nat.even_iff] at hz
  exact tableRow_of_labels h1 h2 (by omega) (by omega) (by omega)

/-- The row of the table of the proof of Theorem 13(b) for an even start `z` whose cells `z` and
`z + 1` are both fixed. -/
theorem tableRow_even {c : Equiv.Perm ℕ+} {z : ℕ+} (hz : Even (z : ℕ)) (h1 : (c z : ℕ) = z)
    (h2 : (c (z + 1) : ℕ) = (z : ℕ) + 1) :
    TableRow c z z ((z : ℕ) + 1) ((z : ℕ) + 2) ((z : ℕ) + 3) ((z : ℕ) + 2) := by
  rw [Nat.even_iff] at hz
  exact tableRow_of_labels h1 h2 (by omega) (by omega) (by omega)

/-- The sentence after the table in the proof of Theorem 13(b): the starts other than `1` and those
in the groups `p - 1, p, p + 1, p + 2` split into pairs `{2i, 2i + 1}` of neighbouring starts. The
pair of a start `x` has `i = x / 2`. If `2i + 1 ∈ P`, its starts are `p - 1` and `p`; if
`2i - 1 ∈ P`, they are `p + 1` and `p + 2`; otherwise it is a remaining pair. -/
theorem start_cases (x : ℕ+) :
    (x : ℕ) = 1 ∨
    (∃ p ∈ P, (x : ℕ) = p - 1 ∨ (x : ℕ) = p ∨ (x : ℕ) = p + 1 ∨ (x : ℕ) = p + 2) ∨
    ∃ i, 1 ≤ i ∧ 2 * i - 1 ∉ P ∧ 2 * i + 1 ∉ P ∧ ((x : ℕ) = 2 * i ∨ (x : ℕ) = 2 * i + 1) := by
  have hx0 := x.pos
  by_cases h1 : (x : ℕ) = 1
  · exact Or.inl h1
  right
  by_cases hl : 2 * ((x : ℕ) / 2) - 1 ∈ P
  · exact Or.inl ⟨_, hl, by omega⟩
  by_cases hr : 2 * ((x : ℕ) / 2) + 1 ∈ P
  · exact Or.inl ⟨_, hr, by omega⟩
  exact Or.inr ⟨(x : ℕ) / 2, by omega, hl, hr, by omega⟩

/-- The end of the sentence after the table in the proof of Theorem 13(b): the cells `2i`, `2i + 1`
and `2i + 2` of a remaining pair are all fixed, since `2i - 1 ∉ P` and `2i + 1 ∉ P`, and the
elements of `P` are odd. -/
theorem swapPerm_pair_cells (hodd : ∀ p ∈ P, Odd p) (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q)
    {i : ℕ} (hi1 : 2 * i - 1 ∉ P) (hi2 : 2 * i + 1 ∉ P) {n : ℕ+}
    (hn : (n : ℕ) = 2 * i ∨ (n : ℕ) = 2 * i + 1 ∨ (n : ℕ) = 2 * i + 2) :
    (swapPerm P n : ℕ) = n := by
  have hpar : ∀ m ∈ P, m % 2 = 1 := fun m hm => Nat.odd_iff.mp (hodd m hm)
  refine swapPerm_of_fixed (not_succ_mem_of_gap hgap) (fun h => ?_) (fun h => ?_)
  · rcases hn with hn | hn | hn
    · have := hpar _ h
      omega
    · exact hi2 (hn ▸ h)
    · have := hpar _ h
      omega
  · rcases hn with hn | hn | hn
    · exact hi1 (hn ▸ h)
    · have := hpar _ h
      omega
    · exact hi2 (by rwa [hn, show 2 * i + 2 - 1 = 2 * i + 1 by omega] at h)

open Classical in
/-- The smallest start of the class of the start `z`, among the classes of equal `F` in the proof of
Theorem 13(b). An even `z` with `z - 1 ∈ P` is the start `p + 1` of a pair `{p - 1, p + 1}`, whose
smallest start is `z - 2`; any other even `z` is the smallest start of its pair. An odd `z` that is
`1`, `p` or `p + 2` is alone in its class; any other odd `z` is the start `2i + 1` of a remaining
pair, whose smallest start is `z - 1`. -/
noncomputable def classStart (P : Set ℕ) (z : ℕ) : ℕ :=
  if Even z then (if z - 1 ∈ P then z - 2 else z)
  else if z = 1 ∨ z ∈ P ∨ z - 2 ∈ P then z else z - 1

open Classical in
/-- The value of `F` on the class with the smallest start `s`, in the proof of Theorem 13(b):
`s + 2` for the pairs, whose smallest start is even, and for the class `{p}`; `s + 1` for the
classes `{1}` and `{p + 2}`. -/
noncomputable def classValue (P : Set ℕ) (s : ℕ) : ℕ :=
  if Even s then s + 2 else if s ∈ P then s + 2 else s + 1

/-- An even `s` with `s - 1 ∉ P` is the smallest start of its class. -/
theorem classStart_of_even {s : ℕ} (he : Even s) (hl : s - 1 ∉ P) : classStart P s = s := by
  unfold classStart
  rw [ite_eq_left he, ite_eq_right hl]

/-- The odd starts `1`, `p` and `p + 2` are the smallest starts of their classes. -/
theorem classStart_of_odd {s : ℕ} (he : ¬ Even s) (h : s = 1 ∨ s ∈ P ∨ s - 2 ∈ P) :
    classStart P s = s := by
  unfold classStart
  rw [ite_eq_right he, ite_eq_left h]

/-- The smallest start of the class of `p + 1` is `p - 1`, for an even `z = p + 1`. -/
theorem classStart_of_even_of_mem {z : ℕ} (he : Even z) (hl : z - 1 ∈ P) :
    classStart P z = z - 2 := by
  unfold classStart
  rw [ite_eq_left he, ite_eq_left hl]

/-- The smallest start of the class of `2i + 1` is `2i`, for an odd `z = 2i + 1` that is not `1`,
`p` or `p + 2`. -/
theorem classStart_of_odd_of_not {z : ℕ} (he : ¬ Even z) (hc : ¬ (z = 1 ∨ z ∈ P ∨ z - 2 ∈ P)) :
    classStart P z = z - 1 := by
  unfold classStart
  rw [ite_eq_right he, ite_eq_right hc]

/-- The value of `F` on a class with an even smallest start, a pair, is `s + 2`. -/
theorem classValue_of_even {s : ℕ} (he : Even s) : classValue P s = s + 2 :=
  ite_eq_left he

/-- The value of `F` on the class `{p}` is `p + 2`. -/
theorem classValue_of_mem {s : ℕ} (he : ¬ Even s) (hs : s ∈ P) : classValue P s = s + 2 := by
  unfold classValue
  rw [ite_eq_right he, ite_eq_left hs]

/-- The value of `F` on the classes `{1}` and `{p + 2}`, with the smallest start `s`, is `s + 1`. -/
theorem classValue_of_not_mem {s : ℕ} (he : ¬ Even s) (hs : s ∉ P) : classValue P s = s + 1 := by
  unfold classValue
  rw [ite_eq_right he, ite_eq_right hs]

/-- The smallest start of a class is a start: it is at least `1`, as `h5` rules out `p - 1 = 0`. -/
theorem one_le_classStart (h5 : ∀ p ∈ P, 5 ≤ p) {z : ℕ} (hz : 1 ≤ z) : 1 ≤ classStart P z := by
  unfold classStart
  split_ifs with he hl hc
  · have := h5 _ hl
    omega
  · exact hz
  · exact hz
  · rw [Nat.even_iff] at he
    omega

/-- The smallest start of a class is the smallest start of its own class. -/
theorem classStart_classStart (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) (z : ℕ) :
    classStart P (classStart P z) = classStart P z := by
  by_cases he : Even z
  · by_cases hl : z - 1 ∈ P
    · -- `z = p + 1`: the smallest start `p - 1` is even, and `p - 2 ∉ P`
      have hp := h5 _ hl
      rw [classStart_of_even_of_mem he hl]
      refine classStart_of_even (by rw [Nat.even_iff] at he ⊢; omega) fun h => ?_
      have := hgap _ h _ hl (by omega)
      omega
    · rw [classStart_of_even he hl, classStart_of_even he hl]
  · by_cases hc : z = 1 ∨ z ∈ P ∨ z - 2 ∈ P
    · rw [classStart_of_odd he hc, classStart_of_odd he hc]
    · -- `z = 2i + 1`: the smallest start `2i` is even, and `2i - 1 ∉ P`
      rw [classStart_of_odd_of_not he hc]
      refine classStart_of_even (by rw [Nat.even_iff] at he ⊢; omega) fun h => ?_
      exact hc (Or.inr (Or.inr (by rwa [show z - 2 = z - 1 - 1 by omega])))

/-- Every class of the proof of Theorem 13(b) has one value of `F`, which the rows of the table
give: `F(z)` is the value of the class with the smallest start `classStart P z`. -/
theorem firstHoverYes_eq_classValue (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) (z : ℕ+) :
    firstHoverYes (swapPerm P) z = classValue P (classStart P z) := by
  have hz0 := z.pos
  have hpar : ∀ n ∈ P, n % 2 = 1 := fun n hn => Nat.odd_iff.mp (hodd n hn)
  have hz1 : ((z + 1 : ℕ+) : ℕ) = (z : ℕ) + 1 := PNat.add_coe z 1
  rcases start_cases (P := P) z with hz | ⟨p, hp, hz | hz | hz | hz⟩ | ⟨i, hi, hi1, hi2, hz | hz⟩
  · -- the start `1`, whose cells `1` and `2` are fixed: the row of an odd start
    have he : ¬ Even (z : ℕ) := by rw [hz]; exact Nat.not_even_one
    have hm : (z : ℕ) ∉ P := fun h => by have := h5 _ h; omega
    have hfix := (swapPerm_fixed_cells h5 hgap).1
    have hrow := tableRow_odd he (hfix z (by omega)) (by rw [hfix (z + 1) (by omega), hz1])
    rw [hrow.firstHoverYes_eq, classStart_of_odd he (Or.inl hz), classValue_of_not_mem he hm]
  · -- the row `p - 1`
    have hpo := hpar p hp
    have hp5 := h5 p hp
    have he : Even (z : ℕ) := by rw [Nat.even_iff]; omega
    have hl : (z : ℕ) - 1 ∉ P := fun h => by have := hgap _ h _ hp (by omega); omega
    rw [(tableRow_pred hodd h5 hgap hp hz).firstHoverYes_eq, classStart_of_even he hl,
      classValue_of_even he]
    omega
  · -- the row `p`
    have hpo := hpar p hp
    have he : ¬ Even (z : ℕ) := by rw [Nat.even_iff]; omega
    have hm : (z : ℕ) ∈ P := hz ▸ hp
    rw [(tableRow_swap hodd hgap hp hz).firstHoverYes_eq, classStart_of_odd he (Or.inr (Or.inl hm)),
      classValue_of_mem he hm, hz]
  · -- the row `p + 1`, in the pair of smallest start `p - 1`
    have hpo := hpar p hp
    have hp5 := h5 p hp
    have he : Even (z : ℕ) := by rw [Nat.even_iff]; omega
    have hl : (z : ℕ) - 1 ∈ P := by rwa [hz, Nat.add_sub_cancel]
    have he2 : Even ((z : ℕ) - 2) := by rw [Nat.even_iff]; omega
    rw [(tableRow_succ hodd h5 hgap hp hz).firstHoverYes_eq, classStart_of_even_of_mem he hl,
      classValue_of_even he2]
    omega
  · -- the row `p + 2`
    have hpo := hpar p hp
    have he : ¬ Even (z : ℕ) := by rw [Nat.even_iff]; omega
    have hm : (z : ℕ) ∉ P := fun h => by have := hgap _ hp _ h (by omega); omega
    have hc : (z : ℕ) - 2 ∈ P := by rwa [hz, Nat.add_sub_cancel]
    rw [(tableRow_add_two hodd h5 hgap hp hz).firstHoverYes_eq,
      classStart_of_odd he (Or.inr (Or.inr hc)), classValue_of_not_mem he hm, hz]
  · -- the start `2i` of a remaining pair: the row of an even start
    have he : Even (z : ℕ) := by rw [hz]; exact even_two_mul i
    have hl : (z : ℕ) - 1 ∉ P := by rwa [hz]
    have h1 := swapPerm_pair_cells hodd hgap hi1 hi2 (n := z) (Or.inl hz)
    have h2 := swapPerm_pair_cells hodd hgap hi1 hi2 (n := z + 1) (Or.inr (Or.inl (by omega)))
    rw [hz1] at h2
    rw [(tableRow_even he h1 h2).firstHoverYes_eq, classStart_of_even he hl, classValue_of_even he]
  · -- the start `2i + 1` of a remaining pair: the row of an odd start
    have he : ¬ Even (z : ℕ) := by rw [Nat.even_iff]; omega
    have hc : ¬ ((z : ℕ) = 1 ∨ (z : ℕ) ∈ P ∨ (z : ℕ) - 2 ∈ P) := by
      rintro (h | h | h)
      · omega
      · exact hi2 (hz ▸ h)
      · exact hi1 (by rwa [hz, show 2 * i + 1 - 2 = 2 * i - 1 by omega] at h)
    have he1 : Even ((z : ℕ) - 1) := by rw [Nat.even_iff]; omega
    have h1 := swapPerm_pair_cells hodd hgap hi1 hi2 (n := z) (Or.inr (Or.inl hz))
    have h2 := swapPerm_pair_cells hodd hgap hi1 hi2 (n := z + 1) (Or.inr (Or.inr (by omega)))
    rw [hz1] at h2
    rw [(tableRow_odd he h1 h2).firstHoverYes_eq, classStart_of_odd_of_not he hc,
      classValue_of_even he1]
    omega

/-- "Ordered by their smallest starts, the classes have increasing values of `F`" (the proof of
Theorem 13(b)): of two smallest starts `a < b`, the class of `a` has the smaller value. The value at
a smallest start `s` is `s + 1` or `s + 2`, so two smallest starts at least `2` apart are ordered at
once. Of two neighbours, `b = a + 1`: if `a` is odd, `b` is even and has the value `b + 2`; if `a`
is even, then `a - 1 ∉ P`, so `b`, which is neither `1` nor `p + 2`, is some `p`, with the value
`b + 2`. -/
theorem classValue_lt {a b : ℕ} (ha0 : 1 ≤ a) (ha : classStart P a = a)
    (hb : classStart P b = b) (hab : a < b) : classValue P a < classValue P b := by
  have hG : ∀ s, s + 1 ≤ classValue P s ∧ classValue P s ≤ s + 2 := fun s => by
    unfold classValue
    split_ifs <;> omega
  have hGa := hG a
  have hGb := hG b
  rcases Nat.lt_or_ge (a + 1) b with hlt | hge
  · omega
  · obtain rfl : b = a + 1 := by omega
    by_cases he : Even a
    · -- an even `a`: `a - 1 ∉ P`, as `a` is a smallest start
      have hl : a - 1 ∉ P := fun h => by
        have := classStart_of_even_of_mem he h
        rw [Nat.even_iff] at he
        omega
      have he1 : ¬ Even (a + 1) := by rw [Nat.even_iff] at he ⊢; omega
      have hc : a + 1 = 1 ∨ a + 1 ∈ P ∨ a + 1 - 2 ∈ P := by
        by_contra hc
        have := classStart_of_odd_of_not he1 hc
        omega
      -- so `b = a + 1` lies in `P`
      have hmem : a + 1 ∈ P := by
        rcases hc with h | h | h
        · omega
        · exact h
        · rw [show a + 1 - 2 = a - 1 by omega] at h
          exact absurd h hl
      have hGb' := classValue_of_mem he1 hmem
      omega
    · -- an odd `a`: `b` is even
      have he1 : Even (a + 1) := by rw [Nat.even_iff] at he ⊢; omega
      have hGb' := classValue_of_even (P := P) he1
      omega

/-- "So these values are all different" (the proof of Theorem 13(b)): for a smallest start `s`, a
start `z` has the value of `F` of the class of `s` exactly when `s` is the smallest start of its
class. Two different smallest starts have different values, by `classValue_lt`. -/
theorem firstHoverYes_eq_classValue_iff (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {s : ℕ} (hs0 : 1 ≤ s)
    (hs : classStart P s = s) (z : ℕ+) :
    firstHoverYes (swapPerm P) z = classValue P s ↔ classStart P z = s := by
  rw [firstHoverYes_eq_classValue hodd h5 hgap z]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hz := classStart_classStart h5 hgap z
  have hz0 := one_le_classStart h5 z.pos
  rcases Nat.lt_trichotomy (classStart P z) s with hlt | heq | hgt
  · exact absurd h (classValue_lt hz0 hz hs hlt).ne
  · exact heq
  · exact absurd h (classValue_lt hs0 hs hz hgt).ne'

/-- The class `F = 2` of the proof of Theorem 13(b): the start `1` alone. -/
theorem firstHoverYes_eq_two_iff (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) (z : ℕ+) :
    firstHoverYes (swapPerm P) z = 2 ↔ (z : ℕ) = 1 := by
  have hz0 := z.pos
  have hm : (1 : ℕ) ∉ P := fun h => by have := h5 _ h; omega
  have hv : classValue P 1 = 2 := classValue_of_not_mem Nat.not_even_one hm
  have key := firstHoverYes_eq_classValue_iff hodd h5 hgap (s := 1) le_rfl
    (classStart_of_odd Nat.not_even_one (Or.inl rfl)) z
  rw [hv] at key
  rw [key]
  unfold classStart
  simp only [Nat.even_iff]
  split_ifs <;> omega

/-- The class `F = p + 1`, for `p ∈ P`, of the proof of Theorem 13(b): the pair `{p - 1, p + 1}`. -/
theorem firstHoverYes_eq_succ_iff (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {p : ℕ} (hp : p ∈ P) (z : ℕ+) :
    firstHoverYes (swapPerm P) z = p + 1 ↔ (z : ℕ) = p - 1 ∨ (z : ℕ) = p + 1 := by
  have hz0 := z.pos
  have hp5 := h5 p hp
  have hpo := Nat.odd_iff.mp (hodd p hp)
  have he : Even (p - 1) := by rw [Nat.even_iff]; omega
  have hl : p - 1 - 1 ∉ P := fun h => by have := hgap _ h _ hp (by omega); omega
  have hv : classValue P (p - 1) = p + 1 := by
    rw [classValue_of_even he]
    omega
  have key := firstHoverYes_eq_classValue_iff hodd h5 hgap (s := p - 1) (by omega)
    (classStart_of_even he hl) z
  rw [hv] at key
  rw [key]
  unfold classStart
  simp only [Nat.even_iff]
  split_ifs with h1 h2 h3
  · -- `z` even with `z - 1 ∈ P`: `z - 1` and `p` are both in `P`
    have h4 := hgap _ h2 _ hp
    have h6 := hgap _ hp _ h2
    omega
  · have h4 : (z : ℕ) - 1 ≠ p := fun h => h2 (h ▸ hp)
    omega
  · omega
  · have h4 : (z : ℕ) ≠ p := fun h => h3 (Or.inr (Or.inl (h ▸ hp)))
    omega

/-- The class `F = p + 2`, for `p ∈ P`, of the proof of Theorem 13(b): the start `p` alone. -/
theorem firstHoverYes_eq_add_two_iff (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {p : ℕ} (hp : p ∈ P) (z : ℕ+) :
    firstHoverYes (swapPerm P) z = p + 2 ↔ (z : ℕ) = p := by
  have hz0 := z.pos
  have hp5 := h5 p hp
  have hpo := Nat.odd_iff.mp (hodd p hp)
  have he : ¬ Even p := by rw [Nat.even_iff]; omega
  have hv : classValue P p = p + 2 := classValue_of_mem he hp
  have key := firstHoverYes_eq_classValue_iff hodd h5 hgap (s := p) (by omega)
    (classStart_of_odd he (Or.inr (Or.inl hp))) z
  rw [hv] at key
  rw [key]
  unfold classStart
  simp only [Nat.even_iff]
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · have h4 : (z : ℕ) ≠ p := fun h => h3 (Or.inr (Or.inl (h ▸ hp)))
    omega

/-- The class `F = p + 3`, for `p ∈ P`, of the proof of Theorem 13(b): the start `p + 2` alone. -/
theorem firstHoverYes_eq_add_three_iff (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {p : ℕ} (hp : p ∈ P) (z : ℕ+) :
    firstHoverYes (swapPerm P) z = p + 3 ↔ (z : ℕ) = p + 2 := by
  have hz0 := z.pos
  have hp5 := h5 p hp
  have hpo := Nat.odd_iff.mp (hodd p hp)
  have he : ¬ Even (p + 2) := by rw [Nat.even_iff]; omega
  have hm : p + 2 ∉ P := fun h => by have := hgap _ hp _ h (by omega); omega
  have hv : classValue P (p + 2) = p + 3 := classValue_of_not_mem he hm
  have key := firstHoverYes_eq_classValue_iff hodd h5 hgap (s := p + 2) (by omega)
    (classStart_of_odd he (Or.inr (Or.inr (by rwa [Nat.add_sub_cancel])))) z
  rw [hv] at key
  rw [key]
  unfold classStart
  simp only [Nat.even_iff]
  split_ifs with h1 h2 h3
  · omega
  · omega
  · omega
  · have h4 : (z : ℕ) - 2 ≠ p := fun h => h3 (Or.inr (Or.inr (h ▸ hp)))
    omega

/-- The class `F = 2i + 2` of a remaining pair `{2i, 2i + 1}` of the proof of Theorem 13(b), whose
cells `2i`, `2i + 1` and `2i + 2` are all fixed (`2i - 1 ∉ P` and `2i + 1 ∉ P`, for `i ≥ 1`): the
pair itself. -/
theorem firstHoverYes_eq_pair_iff (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {i : ℕ} (hi : 1 ≤ i) (hi1 : 2 * i - 1 ∉ P)
    (hi2 : 2 * i + 1 ∉ P) (z : ℕ+) :
    firstHoverYes (swapPerm P) z = 2 * i + 2 ↔ (z : ℕ) = 2 * i ∨ (z : ℕ) = 2 * i + 1 := by
  have hz0 := z.pos
  have he : Even (2 * i) := even_two_mul i
  have hv : classValue P (2 * i) = 2 * i + 2 := classValue_of_even he
  have key := firstHoverYes_eq_classValue_iff hodd h5 hgap (s := 2 * i) (by omega)
    (classStart_of_even he hi1) z
  rw [hv] at key
  rw [key]
  unfold classStart
  simp only [Nat.even_iff]
  split_ifs with h1 h2 h3
  · have h4 : (z : ℕ) - 1 ≠ 2 * i + 1 := fun h => hi2 (h ▸ h2)
    have h6 : (z : ℕ) - 1 ≠ 2 * i - 1 := fun h => hi1 (h ▸ h2)
    omega
  · omega
  · have h4 : (z : ℕ) ≠ 2 * i + 1 := fun h => by
      rcases h3 with h' | h' | h'
      · omega
      · exact hi2 (h ▸ h')
      · rw [h, show 2 * i + 1 - 2 = 2 * i - 1 by omega] at h'
        exact hi1 h'
    omega
  · omega

/-- The classes of equal `F` in the proof of Theorem 13(b), which are the consistent-start sets at
the trolley's first "Yes" (`hoverMarchStarts_hover`). The class of a start `x`, by `start_cases`,
is: the start `1` alone, with `F = 2`; for `p ∈ P`, the pair `{p - 1, p + 1}`, with `F = p + 1`, and
the starts `p` and `p + 2` alone, with `F = p + 2` and `F = p + 3`; or a remaining pair
`{2i, 2i + 1}`, with `F = 2i + 2`. Ordered by their smallest starts, the classes have increasing
values of `F` (`classValue_lt`), so these values are all different, and each class is exactly the
set of the starts with its value of `F` (`firstHoverYes_eq_classValue_iff`,
`firstHoverYes_eq_two_iff` and the four lemmas after it). -/
theorem firstHoverYes_classes (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) (x : ℕ+) :
    ((x : ℕ) = 1 ∧ firstHoverYes (swapPerm P) x = 2 ∧
      ∀ z : ℕ+, firstHoverYes (swapPerm P) z = firstHoverYes (swapPerm P) x ↔ z = x) ∨
    (∃ p ∈ P, ((x : ℕ) = p - 1 ∨ (x : ℕ) = p + 1) ∧ firstHoverYes (swapPerm P) x = p + 1 ∧
      ∀ z : ℕ+, firstHoverYes (swapPerm P) z = firstHoverYes (swapPerm P) x ↔
        (z : ℕ) = p - 1 ∨ (z : ℕ) = p + 1) ∨
    ((x : ℕ) ∈ P ∧ firstHoverYes (swapPerm P) x = x + 2 ∧
      ∀ z : ℕ+, firstHoverYes (swapPerm P) z = firstHoverYes (swapPerm P) x ↔ z = x) ∨
    (∃ p ∈ P, (x : ℕ) = p + 2 ∧ firstHoverYes (swapPerm P) x = p + 3 ∧
      ∀ z : ℕ+, firstHoverYes (swapPerm P) z = firstHoverYes (swapPerm P) x ↔ z = x) ∨
    (∃ i, 1 ≤ i ∧ 2 * i - 1 ∉ P ∧ 2 * i + 1 ∉ P ∧ ((x : ℕ) = 2 * i ∨ (x : ℕ) = 2 * i + 1) ∧
      firstHoverYes (swapPerm P) x = 2 * i + 2 ∧
      ∀ z : ℕ+, firstHoverYes (swapPerm P) z = firstHoverYes (swapPerm P) x ↔
        (z : ℕ) = 2 * i ∨ (z : ℕ) = 2 * i + 1) := by
  have hinj : ∀ z : ℕ+, (z : ℕ) = x ↔ z = x := fun z => PNat.coe_inj
  rcases start_cases (P := P) x with hx | ⟨p, hp, hx | hx | hx | hx⟩ | ⟨i, hi, hi1, hi2, hx⟩
  · -- the start `1`, alone
    left
    have hF := (firstHoverYes_eq_two_iff hodd h5 hgap x).mpr hx
    refine ⟨hx, hF, fun z => ?_⟩
    rw [hF, firstHoverYes_eq_two_iff hodd h5 hgap z, ← hx, hinj]
  · -- `x = p - 1`, in the pair `{p - 1, p + 1}`
    right; left
    have hF := (firstHoverYes_eq_succ_iff hodd h5 hgap hp x).mpr (Or.inl hx)
    refine ⟨p, hp, Or.inl hx, hF, fun z => ?_⟩
    rw [hF]
    exact firstHoverYes_eq_succ_iff hodd h5 hgap hp z
  · -- `x = p`, alone
    right; right; left
    have hF := (firstHoverYes_eq_add_two_iff hodd h5 hgap hp x).mpr hx
    refine ⟨hx ▸ hp, by rw [hF, hx], fun z => ?_⟩
    rw [hF, firstHoverYes_eq_add_two_iff hodd h5 hgap hp z, ← hx, hinj]
  · -- `x = p + 1`, in the pair `{p - 1, p + 1}`
    right; left
    have hF := (firstHoverYes_eq_succ_iff hodd h5 hgap hp x).mpr (Or.inr hx)
    refine ⟨p, hp, Or.inr hx, hF, fun z => ?_⟩
    rw [hF]
    exact firstHoverYes_eq_succ_iff hodd h5 hgap hp z
  · -- `x = p + 2`, alone
    right; right; right; left
    have hF := (firstHoverYes_eq_add_three_iff hodd h5 hgap hp x).mpr hx
    refine ⟨p, hp, hx, hF, fun z => ?_⟩
    rw [hF, firstHoverYes_eq_add_three_iff hodd h5 hgap hp z, ← hx, hinj]
  · -- a remaining pair `{2i, 2i + 1}`
    right; right; right; right
    have hF := (firstHoverYes_eq_pair_iff hodd h5 hgap hi hi1 hi2 x).mpr hx
    refine ⟨i, hi, hi1, hi2, hx, hF, fun z => ?_⟩
    rw [hF]
    exact firstHoverYes_eq_pair_iff hodd h5 hgap hi hi1 hi2 z

end Classes

/-! ### Marching, and the retrieval times of `H` on `c_P` -/

section RetrievalTimesOfH

variable {P : Set ℕ}

/-- A class with a single start is guessed at once, at the time `F` (the proof of Theorem 13(b)):
if no start other than `x` has `F(z) = F(x)`, then `H` wins on `x`, with `T_H(x) = F(x)`. Before the
trolley's first "Yes" the consistent-start set is not a singleton
(`hoverMarchStarts_before_first_yes`), and at the time `F(x)` it is the class, `{x}`
(`hoverMarchStarts_hover`). -/
theorem hoverThenMarch_single (hP : ∀ p ∈ P, p + 1 ∉ P) {x : ℕ+}
    (hx : ∀ z : ℕ+, firstHoverYes (swapPerm P) z = firstHoverYes (swapPerm P) x → z = x) :
    WinsOn (swapPerm P) (hoverThenMarch (swapPerm P)) x ∧
      retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) x =
        firstHoverYes (swapPerm P) x := by
  apply hoverThenMarch_wins_at
  · exact fun s hs => (hoverMarchStarts_before_first_yes hP x hs).2
  · refine ⟨x, ?_⟩
    rw [(hoverMarchStarts_hover (swapPerm P) x).2]
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨hx z, fun h => h ▸ rfl⟩

/-- *Marching*, in the proof of Theorem 13(b): from the trolley's first "Yes" on, when `F(x)` is
even, `H` marches from the displacement `0` (its debt is fixed at `F`): the displacement at a time
`t ≥ F(x)` is `t - F(x)`. And for `t ≥ F(x)` a start `z` lies in `S_t` exactly when it lies in
`S_{F(x)}` and reports what `x` reports at every time `F(x) < s ≤ t`. -/
theorem hoverMarchStarts_march (c : Equiv.Perm ℕ+) (x : ℕ+) (hF : Even (firstHoverYes c x)) :
    (∀ t, firstHoverYes c x ≤ t → displacement (hoverMarchMove (firstHoverYes c x)) t =
      (t : ℤ) - firstHoverYes c x) ∧
    ∀ t, firstHoverYes c x ≤ t → ∀ z : ℕ+, z ∈ hoverMarchStarts c x t ↔
      z ∈ hoverMarchStarts c x (firstHoverYes c x) ∧
        ∀ s, firstHoverYes c x < s → s ≤ t →
          report c (z + displacement (hoverMarchMove (firstHoverYes c x)) s) s =
            report c (x + displacement (hoverMarchMove (firstHoverYes c x)) s) s := by
  have hF' := Nat.even_iff.mp hF
  refine ⟨fun t ht => ?_, fun t ht z => ⟨fun hz => ⟨fun s hs hst => hz s hs (hst.trans ht),
    fun s hs hst => (hz s (by have := (firstHoverYes_spec c x).2.2; omega) hst).2⟩,
    fun ⟨hz, hrep⟩ s hs hst => ?_⟩⟩
  · rw [displacement_hoverMarchMove]
    split_ifs <;> omega
  · rcases Nat.lt_or_ge (firstHoverYes c x) s with hlt | hge
    · refine ⟨?_, hrep s hlt hst⟩
      have := displacement_hoverMarchMove_nonneg (firstHoverYes c x) s
      have := z.pos
      omega
    · exact hz s hs hge

/-- *Marching*, for the pair `{p - 1, p + 1}` of the proof of Theorem 13(b), `p ∈ P`. Its value
`F = p + 1` is even, so `H` marches from the displacement `0`. At the time `p + 2` the start `p - 1`
stands on the cell `p`, of label `p + 1`, and reports "Yes", while `p + 1` stands on the cell
`p + 2`, of label `p + 2`, and reports "No". So `H` guesses at the time `p + 2`, and not before (the
pair is still consistent at the time `p + 1`, and before it the set is not a singleton,
`hoverMarchStarts_before_first_yes`): `H` wins on both starts, with `T_H = p + 2`. -/
theorem hoverThenMarch_swap_pair (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {p : ℕ} (hp : p ∈ P) {x : ℕ+}
    (hx : (x : ℕ) = p - 1 ∨ (x : ℕ) = p + 1) :
    WinsOn (swapPerm P) (hoverThenMarch (swapPerm P)) x ∧
      retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) x = p + 2 := by
  have hP := not_succ_mem_of_gap hgap
  have hp5 := h5 p hp
  have hpo := Nat.odd_iff.mp (hodd p hp)
  -- the class: `F(x) = p + 1`, and `S_{p+1} = {p - 1, p + 1}`
  have hF : firstHoverYes (swapPerm P) x = p + 1 :=
    (firstHoverYes_eq_succ_iff hodd h5 hgap hp x).mpr hx
  have hFe : Even (firstHoverYes (swapPerm P) x) := by rw [hF, Nat.even_iff]; omega
  obtain ⟨-, hhov⟩ := hoverMarchStarts_hover (swapPerm P) x
  obtain ⟨hmarch1, hmarch2⟩ := hoverMarchStarts_march (swapPerm P) x hFe
  have hclass : ∀ z : ℕ+, z ∈ hoverMarchStarts (swapPerm P) x (p + 1) ↔
      (z : ℕ) = p - 1 ∨ (z : ℕ) = p + 1 := by
    intro z
    rw [← hF, hhov, Set.mem_ofPred_eq, hF]
    exact firstHoverYes_eq_succ_iff hodd h5 hgap hp z
  -- at the time `p + 2`, the displacement is `1`: the start `p - 1` reports Yes, `p + 1` reports No
  have hD : displacement (hoverMarchMove (firstHoverYes (swapPerm P) x)) (p + 2) = 1 := by
    rw [hmarch1 (p + 2) (by omega), hF]
    push_cast
    ring
  have hrep : ∀ z : ℕ+, ((z : ℕ) = p - 1 ∨ (z : ℕ) = p + 1) →
      (report (swapPerm P) (z + displacement (hoverMarchMove (firstHoverYes (swapPerm P) x))
        (p + 2)) (p + 2) = true ↔ (z : ℕ) = p - 1) := by
    intro z hz
    rw [hD]
    rcases hz with hz | hz
    · -- the cell `p`, of label `p + 1`: Yes
      obtain ⟨n, hn⟩ := exists_pnat_of_one_le (show (1 : ℤ) ≤ p by omega)
      have hn' : (n : ℕ) = p := by omega
      have hc : (swapPerm P n : ℕ) = p + 1 := by
        rw [swapPerm_of_mem hP (n := n) (by rw [hn']; exact hp), hn']
      have hcell : (z : ℤ) + 1 = (n : ℤ) := by omega
      rw [hcell, report_coe, hc, decide_eq_true_eq]
      omega
    · -- the cell `p + 2`, fixed, of label `p + 2`: No
      have h2 : p + 2 ∉ P := fun h => by have := hgap p hp (p + 2) h (by omega); omega
      obtain ⟨n, hn⟩ := exists_pnat_of_one_le (show (1 : ℤ) ≤ p + 2 by omega)
      have hn' : (n : ℕ) = p + 2 := by omega
      have hc : (swapPerm P n : ℕ) = p + 2 := by
        rw [swapPerm_of_fixed hP (n := n) (by rw [hn']; exact h2)
          (by rw [hn', show p + 2 - 1 = p + 1 by omega]; exact hP p hp), hn']
      have hcell : (z : ℤ) + 1 = (n : ℤ) := by omega
      rw [hcell, report_coe, hc, decide_eq_true_eq]
      omega
  -- so `H` guesses at the time `p + 2`, and not before
  apply hoverThenMarch_wins_at
  · intro s hs
    rcases Nat.lt_or_ge s (p + 1) with hlt | hge
    · exact (hoverMarchStarts_before_first_yes hP x (by omega)).2
    · obtain rfl : s = p + 1 := by omega
      rintro ⟨w, hw⟩
      have ha := (hclass (p - 1).toPNat').mpr (Or.inl (PNat.toPNat'_coe (by omega)))
      have hb := (hclass (p + 1).toPNat').mpr (Or.inr (PNat.toPNat'_coe (by omega)))
      rw [hw, Set.mem_singleton_iff] at ha hb
      have h := congrArg (fun n : ℕ+ => (n : ℕ)) (ha.trans hb.symm)
      simp only [PNat.toPNat'_coe (show 0 < p - 1 by omega),
        PNat.toPNat'_coe (show 0 < p + 1 by omega)] at h
      omega
  · refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr
      ⟨self_mem_hoverMarchStarts _ x _, fun z hz => ?_⟩⟩
    obtain ⟨hzF, hzrep⟩ := (hmarch2 (p + 2) (by omega) z).mp hz
    rw [hF] at hzF
    have hz' := (hclass z).mp hzF
    -- `z` and `x` report alike at the time `p + 2`, so `z = x`
    have h1 := hrep z hz'
    rw [hzrep (p + 2) (by omega) le_rfl] at h1
    have hiff := h1.symm.trans (hrep x hx)
    exact PNat.coe_injective (by omega)

/-- `next_P(y) = min {p ∈ P : p ≥ y}` (`sInf {p ∈ P | y ≤ p}`) exists for an infinite `P`: it lies
in `P`, it is at least `y`, and it is at most every element of `P` that is at least `y`. -/
theorem nextP_spec (hinf : P.Infinite) (y : ℕ) :
    sInf {p ∈ P | y ≤ p} ∈ P ∧ y ≤ sInf {p ∈ P | y ≤ p} ∧
      ∀ q ∈ P, y ≤ q → sInf {p ∈ P | y ≤ p} ≤ q := by
  obtain ⟨q, hq, hyq⟩ := hinf.exists_gt y
  have hmem := Nat.sInf_mem (s := {p ∈ P | y ≤ p}) ⟨q, hq, hyq.le⟩
  exact ⟨hmem.1, hmem.2, fun q hq hyq => Nat.sInf_le ⟨hq, hyq⟩⟩

/-- Reading the cells of `c_P`, for the pairs `{2i, 2i + 1}` of the proof of Theorem 13(b): a cell
`k ≥ 1` has a label at most `k + 1`, so it reports "Yes" from the time `k + 2` on; and at the time
`k + 1` it reports "No" exactly when `k ∈ P`, its label then being `k + 1`. -/
theorem report_swapPerm (hP : ∀ p ∈ P, p + 1 ∉ P) {k : ℤ} (hk : 1 ≤ k) (t : ℕ) :
    (k + 2 ≤ t → report (swapPerm P) k t = true) ∧
    ((t : ℤ) = k + 1 → (report (swapPerm P) k t = false ↔ t - 1 ∈ P)) := by
  obtain ⟨n, rfl⟩ := exists_pnat_of_one_le hk
  obtain ⟨-, h2, h3⟩ := swapPerm_bounds hP n
  rw [report_coe]
  refine ⟨fun ht => by simp only [decide_eq_true_eq]; omega, fun ht => ?_⟩
  have htn : t - 1 = (n : ℕ) := by omega
  rw [htn, ← h3]
  simp only [decide_eq_false_iff_not, not_lt]
  omega

/-- *Marching*, for a remaining pair `{2i, 2i + 1}` of the proof of Theorem 13(b), whose cells `2i`,
`2i + 1` and `2i + 2` are all fixed. Its value `F = 2i + 2` is even, so `H` marches from the
displacement `0`. At every time `t > 2i + 2` the start `2i` stands on the cell `t - 2`, whose label
is at most `t - 1`, and reports "Yes", while `2i + 1` stands on the cell `t - 1` and reports "No"
exactly when `c_P(t - 1) = t`, that is, when `t - 1 ∈ P` (`report_swapPerm`). So `H` guesses at the
time `next_P(2i + 2) + 1`, and not before: `H` wins on both starts, with
`T_H = next_P(2i + 2) + 1`. -/
theorem hoverThenMarch_fixed_pair (hinf : P.Infinite) (hodd : ∀ p ∈ P, Odd p)
    (h5 : ∀ p ∈ P, 5 ≤ p) (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {i : ℕ} (hi : 1 ≤ i)
    (hi1 : 2 * i - 1 ∉ P) (hi2 : 2 * i + 1 ∉ P) {x : ℕ+}
    (hx : (x : ℕ) = 2 * i ∨ (x : ℕ) = 2 * i + 1) :
    WinsOn (swapPerm P) (hoverThenMarch (swapPerm P)) x ∧
      retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) x =
        sInf {p ∈ P | 2 * i + 2 ≤ p} + 1 := by
  have hP := not_succ_mem_of_gap hgap
  -- the class: `F(x) = 2i + 2`, and `S_{2i+2} = {2i, 2i + 1}`
  have hF : firstHoverYes (swapPerm P) x = 2 * i + 2 :=
    (firstHoverYes_eq_pair_iff hodd h5 hgap hi hi1 hi2 x).mpr hx
  have hFe : Even (firstHoverYes (swapPerm P) x) := by rw [hF, Nat.even_iff]; omega
  obtain ⟨-, hhov⟩ := hoverMarchStarts_hover (swapPerm P) x
  obtain ⟨hmarch1, hmarch2⟩ := hoverMarchStarts_march (swapPerm P) x hFe
  have hclass : ∀ z : ℕ+, z ∈ hoverMarchStarts (swapPerm P) x (2 * i + 2) ↔
      (z : ℕ) = 2 * i ∨ (z : ℕ) = 2 * i + 1 := by
    intro z
    rw [← hF, hhov, Set.mem_ofPred_eq, hF]
    exact firstHoverYes_eq_pair_iff hodd h5 hgap hi hi1 hi2 z
  -- `N = next_P(2i + 2)`: in `P`, odd, so `N ≥ 2i + 3`; no element of `P` lies in `[2i + 2, N)`
  obtain ⟨hN, hNge, hNle⟩ := nextP_spec hinf (2 * i + 2)
  set N := sInf {p ∈ P | 2 * i + 2 ≤ p} with hNdef
  have hNo := Nat.odd_iff.mp (hodd N hN)
  -- at a time `s > 2i + 2`, the start `2i` reports Yes, and `2i + 1` reports Yes iff `s - 1 ∉ P`
  have hrep : ∀ z : ℕ+, ((z : ℕ) = 2 * i ∨ (z : ℕ) = 2 * i + 1) → ∀ s, 2 * i + 2 < s →
      (report (swapPerm P) (z + displacement (hoverMarchMove (firstHoverYes (swapPerm P) x)) s) s =
        true ↔ ((z : ℕ) = 2 * i ∨ s - 1 ∉ P)) := by
    intro z hz s hs
    rw [hmarch1 s (by omega), hF]
    rcases hz with hz | hz
    · -- the cell `s - 2`, whose label is at most `s - 1`: Yes
      rw [(report_swapPerm hP (k := (z : ℤ) + ((s : ℤ) - ((2 * i + 2 : ℕ) : ℤ)))
        (by push_cast; omega) s).1 (by push_cast; omega)]
      simp [hz]
    · -- the cell `s - 1`: No exactly when `s - 1 ∈ P`
      have h := (report_swapPerm hP (k := (z : ℤ) + ((s : ℤ) - ((2 * i + 2 : ℕ) : ℤ)))
        (by push_cast; omega) s).2 (by push_cast; omega)
      have hne : (z : ℕ) ≠ 2 * i := by omega
      simp only [hne, false_or]
      constructor
      · intro htrue hmem
        rw [h.mpr hmem] at htrue
        exact Bool.false_ne_true htrue
      · intro hnot
        cases hb : report (swapPerm P) ((z : ℤ) + ((s : ℤ) - ((2 * i + 2 : ℕ) : ℤ))) s
        · exact absurd (h.mp hb) hnot
        · rfl
  -- up to the time `N`, both starts of the pair report Yes, and stay consistent
  have hyes : ∀ z : ℕ+, ((z : ℕ) = 2 * i ∨ (z : ℕ) = 2 * i + 1) → ∀ s, 2 * i + 2 < s → s ≤ N →
      report (swapPerm P) (z + displacement (hoverMarchMove (firstHoverYes (swapPerm P) x)) s) s =
        true := by
    intro z hz s hs hsN
    refine (hrep z hz s hs).mpr (Or.inr fun hmem => ?_)
    have := hNle _ hmem (by omega)
    omega
  have hstay : ∀ z : ℕ+, ((z : ℕ) = 2 * i ∨ (z : ℕ) = 2 * i + 1) → ∀ t, 2 * i + 2 ≤ t → t ≤ N →
      z ∈ hoverMarchStarts (swapPerm P) x t := by
    intro z hz t ht htN
    rw [hmarch2 t (by omega)]
    refine ⟨by rw [hF]; exact (hclass z).mpr hz, fun s hs hst => ?_⟩
    rw [hyes z hz s (by omega) (by omega), hyes x hx s (by omega) (by omega)]
  -- so `H` guesses at the time `N + 1`, and not before
  apply hoverThenMarch_wins_at
  · intro s hs
    rcases Nat.lt_or_ge s (2 * i + 2) with hlt | hge
    · exact (hoverMarchStarts_before_first_yes hP x (by omega)).2
    · rintro ⟨w, hw⟩
      have ha := hstay (2 * i).toPNat' (Or.inl (PNat.toPNat'_coe (by omega))) s hge (by omega)
      have hb := hstay (2 * i + 1).toPNat' (Or.inr (PNat.toPNat'_coe (by omega))) s hge
        (by omega)
      rw [hw, Set.mem_singleton_iff] at ha hb
      have h := congrArg (fun n : ℕ+ => (n : ℕ)) (ha.trans hb.symm)
      simp only [PNat.toPNat'_coe (show 0 < 2 * i by omega),
        PNat.toPNat'_coe (show 0 < 2 * i + 1 by omega)] at h
      omega
  · refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr
      ⟨self_mem_hoverMarchStarts _ x _, fun z hz => ?_⟩⟩
    obtain ⟨hzF, hzrep⟩ := (hmarch2 (N + 1) (by omega) z).mp hz
    rw [hF] at hzF
    have hz' := (hclass z).mp hzF
    -- at the time `N + 1`, `N ∈ P`: `2i` reports Yes and `2i + 1` reports No, so `z = x`
    have h1 := hrep z hz' (N + 1) (by omega)
    rw [hzrep (N + 1) (by omega) le_rfl] at h1
    have hiff := h1.symm.trans (hrep x hx (N + 1) (by omega))
    have hNmem : ¬ (N + 1 - 1 ∉ P) := by simpa using hN
    simp only [hNmem, or_false] at hiff
    exact PNat.coe_injective (by omega)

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

Proof, as in the paper. `H` computes `S_t` with its own displacements, which along its play are the
play's (`hoverThenMarch_consistentStarts`, through the bridge `historyMove_hoverThenMarch`), and
guesses correctly when `S_t` is a singleton (`hoverThenMarch_step`); its play follows the moves
`hoverMarchMove (F x)` until then (`hoverThenMarch_play`, `hoverThenMarch_wins_at`). *Hovering.*
While `H` hovers, a start `z` reads the cell `z + 1` at odd times and the cell `z` at even times
(`report_hover`), so it reports "No" until the first time `F(z)` that is either even and larger than
`c_P(z)`, or odd and larger than `c_P(z + 1)` (`firstHoverYes`). Until the trolley first says "Yes",
`H` does not guess: at a time `t` at which the trolley has said only "No", every start `z > t` is
still consistent, since its cells carry labels at least `z - 1 ≥ t` (`le_firstHoverYes`,
`hoverMarchStarts_before_first_yes`). So the trolley's first "Yes" comes at `F(x)`, and the starts
still consistent then are exactly those with `F(z) = F(x)` (`hoverMarchStarts_hover`). *Classes of
equal `F`.* The hypotheses make the cells `1, …, 4` fixed, and, for every `p ∈ P`, the cells
`p - 2`, `p - 1`, `p + 2` and `p + 3` (`swapPerm_fixed_cells`). The table computes `F` near a swap,
and for a start whose cells `z` and `z + 1` are both fixed (`TableRow`, `tableRow_pred` and the five
lemmas after it, with its columns `firstHoverYes_eq_min`). The other starts split into pairs
`{2i, 2i + 1}` whose cells `2i`, `2i + 1` and `2i + 2` are all fixed (`start_cases`,
`swapPerm_pair_cells`). So the classes of equal `F` (`firstHoverYes_classes`) are: the start `1`
alone, with `F = 2`; for every `p ∈ P`, the pair `{p - 1, p + 1}`, with `F = p + 1`, and the starts
`p` and `p + 2` alone, with `F = p + 2` and `F = p + 3`; every remaining pair `{2i, 2i + 1}`, with
`F = 2i + 2`. Ordered by their smallest starts, the classes have increasing values of `F`
(`classStart`, `classValue_lt`), so these values are all different
(`firstHoverYes_eq_classValue_iff`), and these classes are exactly the consistent-start sets at the
trolley's first "Yes". *Marching.* A class with a single start is guessed at once, at the time `F`
(`hoverThenMarch_single`). Each class with two starts has an even `F`, so `H` marches from the
displacement `0` (`hoverMarchStarts_march`); it guesses at the time `p + 2` for `{p - 1, p + 1}`
(`hoverThenMarch_swap_pair`), and at the time `next_P(2i + 2) + 1` for `{2i, 2i + 1}`
(`hoverThenMarch_fixed_pair`). In every case `T_H(x) ≤ next_P(x + 2) + 1`: for a pair `{2i, 2i + 1}`
because `x + 2 ≥ 2i + 2`; for the classes near `p ∈ P` because `H` guesses by the time `p + 3`,
while `next_P(x + 2) ≥ p + 4` when `x ≥ p - 1`; and for the start `1` because `T_H(1) = 2`.
-/
theorem hoverThenMarch_wins_fast (P : Set ℕ) (hinf : P.Infinite) (hodd : ∀ p ∈ P, Odd p)
    (h5 : ∀ p ∈ P, 5 ≤ p) (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) :
    (∀ x : ℕ+, WinsOn (swapPerm P) (hoverThenMarch (swapPerm P)) x) ∧
    ∀ x : ℕ+, retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) x ≤
      sInf {p ∈ P | (x : ℕ) + 2 ≤ p} + 1 := by
  have hP := not_succ_mem_of_gap hgap
  -- every start, by its class
  have key : ∀ x : ℕ+, WinsOn (swapPerm P) (hoverThenMarch (swapPerm P)) x ∧
      retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) x ≤
        sInf {p ∈ P | (x : ℕ) + 2 ≤ p} + 1 := by
    intro x
    obtain ⟨hN, hxN, -⟩ := nextP_spec hinf ((x : ℕ) + 2)
    -- near a swap `p`, `next_P(x + 2) ≥ p + 4` when `x ≥ p - 1`
    have hnear : ∀ p ∈ P, p ≤ (x : ℕ) + 1 → p + 4 ≤ sInf {p ∈ P | (x : ℕ) + 2 ≤ p} :=
      fun p hp hpx => hgap p hp _ hN (by omega)
    rcases firstHoverYes_classes hodd h5 hgap x with
      ⟨hx1, hF, hcl⟩ | ⟨p, hp, hxp, hF, -⟩ | ⟨hxP, hF, hcl⟩ | ⟨p, hp, hxp, hF, hcl⟩ |
      ⟨i, hi, hi1, hi2, hxi, hF, -⟩
    · -- the start `1`, alone: `T_H(1) = 2`
      obtain ⟨hwin, hT⟩ := hoverThenMarch_single hP fun z hz => (hcl z).mp hz
      have := h5 _ hN
      exact ⟨hwin, by omega⟩
    · -- the pair `{p - 1, p + 1}`: `T_H(x) = p + 2`
      obtain ⟨hwin, hT⟩ := hoverThenMarch_swap_pair hodd h5 hgap hp hxp
      have := hnear p hp (by omega)
      exact ⟨hwin, by omega⟩
    · -- the start `p = x ∈ P`, alone: `T_H(x) = x + 2`
      obtain ⟨hwin, hT⟩ := hoverThenMarch_single hP fun z hz => (hcl z).mp hz
      have := hnear x hxP (by omega)
      exact ⟨hwin, by omega⟩
    · -- the start `p + 2`, alone: `T_H(x) = p + 3`
      obtain ⟨hwin, hT⟩ := hoverThenMarch_single hP fun z hz => (hcl z).mp hz
      have := hnear p hp (by omega)
      exact ⟨hwin, by omega⟩
    · -- a pair `{2i, 2i + 1}`: `T_H(x) = next_P(2i + 2) + 1 ≤ next_P(x + 2) + 1`
      obtain ⟨hwin, hT⟩ := hoverThenMarch_fixed_pair hinf hodd h5 hgap hi hi1 hi2 hxi
      have := (nextP_spec hinf (2 * i + 2)).2.2 _ hN (by omega)
      exact ⟨hwin, by omega⟩
  exact ⟨fun x => (key x).1, fun x => (key x).2⟩

/-- A fact from inside the proof of Theorem 13(b), which the proof of Corollary 15 uses: for
`p ∈ P`, the even start `p - 1` has `T_H(p - 1) = p + 2`, since the pair `{p - 1, p + 1}` is
resolved at that time and not before (`hoverThenMarch_swap_pair`). -/
theorem retrievalTime_hoverThenMarch_pred (hodd : ∀ p ∈ P, Odd p) (h5 : ∀ p ∈ P, 5 ≤ p)
    (hgap : ∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) {p : ℕ} (hp : p ∈ P) :
    retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) (p - 1).toPNat' = p + 2 :=
  (hoverThenMarch_swap_pair hodd h5 hgap hp
    (Or.inl (PNat.toPNat'_coe (by have := h5 p hp; omega)))).2

end RetrievalTimesOfH

/-! ## Corollary 14: an exponential price -/

/-- The first step of the proof of Corollary 14: the set `P = {2^k - 1 : k ≥ 3} = {7, 15, 31, …}`
meets the hypotheses of Theorem 13. It is infinite (it contains `2^(N+3) - 1 > N` for every `N`),
its elements are odd and at least `7`, so at least `5`, and two of them, `2^k - 1 < 2^l - 1`, differ
by `2^l - 2^k ≥ 2^k ≥ 8`, so by at least `4`. -/
theorem powSubOne_hyps :
    let P : Set ℕ := {n | ∃ k ≥ 3, n = 2 ^ k - 1}
    P.Infinite ∧ (∀ p ∈ P, Odd p) ∧ (∀ p ∈ P, 5 ≤ p) ∧
      (∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) := by
  intro P
  have h8 : ∀ k ≥ 3, 8 ≤ 2 ^ k := fun k hk =>
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `P` is not bounded above
    refine Set.infinite_of_not_bddAbove fun ⟨N, hN⟩ => ?_
    have h1 := hN ⟨N + 3, by omega, rfl⟩
    have h2 := Nat.lt_two_pow_self (n := N + 3)
    omega
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.odd_iff, pow_succ]
    have := Nat.one_le_two_pow (n := j)
    omega
  · rintro _ ⟨k, hk, rfl⟩
    have := h8 k hk
    omega
  · rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩ hlt
    -- `k < l`, so `2^l ≥ 2 · 2^k`
    have hkl : k + 1 ≤ l := by
      by_contra h
      push Not at h
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show l ≤ k by omega)
      omega
    have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hkl
    rw [pow_succ] at h1
    have := h8 k hk
    omega

/-- The second step of the proof of Corollary 14: the elements of `P = {2^k - 1 : k ≥ 3}` in
increasing order are `p_j = 2^(j+2) - 1`; with `Nat.nth` counting from `0`,
`Nat.nth (· ∈ P) n = 2^(n+3) - 1`, since `n ↦ 2^(n+3) - 1` is strictly increasing with range `P`
(`Nat.nth_comp_of_strictMono`). -/
theorem nth_powSubOne (n : ℕ) :
    Nat.nth (· ∈ ({n | ∃ k ≥ 3, n = 2 ^ k - 1} : Set ℕ)) n = 2 ^ (n + 3) - 1 := by
  have hmono : StrictMono fun k : ℕ => 2 ^ (k + 3) - 1 := by
    intro a b hab
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (show a + 3 < b + 3 by omega)
    have := Nat.one_le_two_pow (n := a + 3)
    simp only
    omega
  have h := Nat.nth_comp_of_strictMono (p := (· ∈ ({n | ∃ k ≥ 3, n = 2 ^ k - 1} : Set ℕ)))
    (n := n) hmono
    (fun k ⟨j, hj, hk⟩ => ⟨j - 3, by simp only; rw [hk, show j - 3 + 3 = j by omega]⟩)
    (fun hf => absurd hf powSubOne_hyps.1)
  have hall : Nat.nth (fun i => 2 ^ (i + 3) - 1 ∈ ({n | ∃ k ≥ 3, n = 2 ^ k - 1} : Set ℕ)) n = n :=
    Nat.nth_of_forall fun k _ => ⟨k + 3, by omega, rfl⟩
  rw [← h, hall]

/-- The third step of the proof of Corollary 14: `next_P(y) ≤ max {7, 2y}` for
`P = {2^k - 1 : k ≥ 3}`. If `y ≤ 7`, because `7 = 2^3 - 1` lies in `P`. If `y ≥ 8`, let
`k = log₂ y + 1`, so that `2^(k-1) ≤ y < 2^k`; then `k ≥ 4`, so `2^k - 1` lies in `P`, and
`y ≤ 2^k - 1 < 2y`. -/
theorem nextP_powSubOne_le (y : ℕ) :
    sInf {p ∈ ({n | ∃ k ≥ 3, n = 2 ^ k - 1} : Set ℕ) | y ≤ p} ≤ max 7 (2 * y) := by
  rcases Nat.lt_or_ge y 8 with hy | hy
  · -- `7 = 2^3 - 1`
    have h7 : 7 ∈ {p ∈ ({n | ∃ k ≥ 3, n = 2 ^ k - 1} : Set ℕ) | y ≤ p} :=
      ⟨⟨3, le_rfl, by norm_num⟩, by omega⟩
    exact (Nat.sInf_le h7).trans (le_max_left _ _)
  · -- `2^k - 1` with `k = log₂ y + 1`
    have h1 : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by norm_num) y
    have h2 := Nat.pow_log_le_self 2 (show y ≠ 0 by omega)
    have hk : 4 ≤ Nat.log 2 y + 1 := by
      by_contra h
      push Not at h
      have h3 : 2 ^ (Nat.log 2 y + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h3
      omega
    have hmem : 2 ^ (Nat.log 2 y + 1) - 1 ∈
        {p ∈ ({n | ∃ k ≥ 3, n = 2 ^ k - 1} : Set ℕ) | y ≤ p} := ⟨⟨_, by omega, rfl⟩, by omega⟩
    refine (Nat.sInf_le hmem).trans ?_
    rw [pow_succ] at h1 ⊢
    omega

/-- **Corollary 14 (An exponential price)**

> Let $P=\{2^k-1:k\ge3\}=\{7,15,31,\dots\}$. On $c_P$, every winning fixed walk $W$ has $T_W(x)\ge
> 2^{\lceil x/4\rceil+2}\ge 4\cdot2^{x/4}$ for every even start $x\ge4$, while the strategy $H$ of
> Theorem 13 has $T_H(x)\le 2x+6$ for every start $x\ge1$.

Formal reading: `P = {2^k - 1 : k ≥ 3}` (subtraction in `ℕ`, exact). For every fixed walk `W` that
wins on every start of `c_P` and every even start `x ≥ 4`: `T_W(x) ≥ 2^(⌈x/4⌉ + 2)`, and
`2^(⌈x/4⌉ + 2) ≥ 4 · 2^(x/4)` in `ℝ` (`2^(x/4)` is the real power). Also `H` wins on every start
and `T_H(x) ≤ 2x + 6`; the paper takes the win of `H` from Theorem 13(b), and it is stated here so
that `T_H` is a genuine retrieval time.

Proof, as in the paper. The set `P` meets the hypotheses of Theorem 13 (`powSubOne_hyps`), with
`p_j = 2^{j+2} - 1` (`nth_powSubOne`). Moreover, `next_P(y) ≤ max {7, 2y}` for every `y`
(`nextP_powSubOne_le`): if `y ≤ 7`, because `7 ∈ P`; if `y ≥ 8`, with `k` such that
`2^{k-1} ≤ y < 2^k`, because `k ≥ 4`, so `2^k - 1` lies in `P`, and `y ≤ 2^k - 1 < 2y`. So
Theorem 13 gives `T_W(x) ≥ p_{⌈x/4⌉} + 1 = 2^{⌈x/4⌉+2}` (`fixed_walks_are_slow`), with
`2^{⌈x/4⌉+2} = 4 · 2^{⌈x/4⌉} ≥ 4 · 2^{x/4}`; and it gives that `H` wins, with
`T_H(x) ≤ max {7, 2x + 4} + 1 ≤ 2x + 6` (`hoverThenMarch_wins_fast`).
-/
theorem exponential_price :
    let P : Set ℕ := {n | ∃ k ≥ 3, n = 2 ^ k - 1}
    (∀ W : Strategy, IsFixedWalk W → (∀ x : ℕ+, WinsOn (swapPerm P) W x) →
      ∀ x : ℕ+, Even (x : ℕ) → 4 ≤ (x : ℕ) →
        2 ^ (⌈((x : ℕ) : ℚ) / 4⌉₊ + 2) ≤ retrievalTime (swapPerm P) W x ∧
        (4 : ℝ) * 2 ^ (((x : ℕ) : ℝ) / 4) ≤ 2 ^ (⌈((x : ℕ) : ℚ) / 4⌉₊ + 2)) ∧
    (∀ x : ℕ+, WinsOn (swapPerm P) (hoverThenMarch (swapPerm P)) x) ∧
    ∀ x : ℕ+, retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) x ≤ 2 * (x : ℕ) + 6 := by
  intro P
  -- `P` meets the hypotheses of Theorem 13, with `p_j = 2^(j+2) - 1`
  obtain ⟨hinf, hodd, h5, hgap⟩ := powSubOne_hyps
  have hnth : ∀ j, Nat.nth (· ∈ P) j = 2 ^ (j + 3) - 1 := nth_powSubOne
  obtain ⟨hHwin, hHT⟩ := hoverThenMarch_wins_fast P hinf hodd h5 hgap
  refine ⟨fun W hW hwin x hx hx4 => ⟨?_, ?_⟩, hHwin, fun x => ?_⟩
  · -- Theorem 13(a): `T_W(x) ≥ p_{⌈x/4⌉} + 1 = 2^(⌈x/4⌉ + 2)`
    have h := fixed_walks_are_slow P hinf hodd h5 hgap W hW hwin x hx hx4
    rw [hnth] at h
    have hc : 1 ≤ ⌈((x : ℕ) : ℚ) / 4⌉₊ := by
      rw [natCeil_div_four]
      omega
    rw [show ⌈((x : ℕ) : ℚ) / 4⌉₊ - 1 + 3 = ⌈((x : ℕ) : ℚ) / 4⌉₊ + 2 by omega] at h
    have := Nat.one_le_two_pow (n := ⌈((x : ℕ) : ℚ) / 4⌉₊ + 2)
    omega
  · -- `2^(⌈x/4⌉ + 2) = 4 · 2^⌈x/4⌉ ≥ 4 · 2^(x/4)`
    have hle : ((x : ℕ) : ℝ) / 4 ≤ ((⌈((x : ℕ) : ℚ) / 4⌉₊ : ℕ) : ℝ) := by
      rw [natCeil_div_four]
      have h1 : (x : ℕ) ≤ 4 * (((x : ℕ) + 3) / 4) := by omega
      have h2 : ((x : ℕ) : ℝ) ≤ 4 * ((((x : ℕ) + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    calc (4 : ℝ) * 2 ^ (((x : ℕ) : ℝ) / 4)
        ≤ 4 * 2 ^ (((⌈((x : ℕ) : ℚ) / 4⌉₊ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hle)
            (by norm_num)
      _ = 2 ^ (⌈((x : ℕ) : ℚ) / 4⌉₊ + 2) := by
          rw [Real.rpow_natCast, pow_add]
          ring
  · -- Theorem 13(b): `T_H(x) ≤ next_P(x + 2) + 1 ≤ max {7, 2x + 4} + 1 ≤ 2x + 6`
    have h1 := hHT x
    have h2 : sInf {p ∈ P | (x : ℕ) + 2 ≤ p} ≤ max 7 (2 * ((x : ℕ) + 2)) :=
      nextP_powSubOne_le _
    have := x.pos
    omega

/-! ## Corollary 15: no bound on the price -/

/-- The set `P` of the proof of Corollary 15, for a function `g : ℕ+ → ℕ+`: `p_1 = 9`, and each
`p_{j+1}` odd with `p_{j+1} ≥ max {p_j + 4, g(p_j + 2)}`. This choice takes
`p_{j+1} = 2 · max {p_j + 4, g(p_j + 2)} + 1`, and `priceSeq g n` is `p_{n+1}`. -/
def priceSeq (g : ℕ+ → ℕ+) : ℕ → ℕ
  | 0 => 9
  | n + 1 => 2 * max (priceSeq g n + 4) (g (priceSeq g n + 2).toPNat') + 1

/-- The properties of the choice in the proof of Corollary 15, with `priceSeq g n = p_{n+1}`: every
`p_j` is odd, `p_j ≥ 4j + 5` (since `p_1 = 9` and `p_{j+1} ≥ p_j + 4`; with `j = n + 1` it reads
`p_{n+1} ≥ 4n + 9`), `p_{j+1} ≥ p_j + 4`, and `p_{j+1} ≥ g(p_j + 2)`. -/
theorem priceSeq_spec (g : ℕ+ → ℕ+) (n : ℕ) :
    Odd (priceSeq g n) ∧ 4 * n + 9 ≤ priceSeq g n ∧ priceSeq g n + 4 ≤ priceSeq g (n + 1) ∧
      (g (priceSeq g n + 2).toPNat' : ℕ) ≤ priceSeq g (n + 1) := by
  have hstep : ∀ n, priceSeq g n + 4 ≤ priceSeq g (n + 1) := fun n => by
    simp only [priceSeq]
    omega
  refine ⟨?_, ?_, hstep n, ?_⟩
  · cases n with
    | zero => exact ⟨4, rfl⟩
    | succ n => exact ⟨_, rfl⟩
  · -- `p_j ≥ 9 + 4(j - 1)`, from `p_1 = 9` and the gaps
    induction n with
    | zero => simp [priceSeq]
    | succ n ih =>
      have := hstep n
      omega
  · simp only [priceSeq]
    omega

/-- The `n`-th element, from `0`, of the range of a strictly increasing `q : ℕ → ℕ` is `q n`
(`Nat.nth_comp_of_strictMono`); in the proof of Corollary 15, `Nat.nth (· ∈ P) n = p_{n+1}`. -/
theorem nth_range_of_strictMono {q : ℕ → ℕ} (hq : StrictMono q) (n : ℕ) :
    Nat.nth (· ∈ Set.range q) n = q n := by
  have h := Nat.nth_comp_of_strictMono (p := (· ∈ Set.range q)) (n := n) hq (fun _ hk => hk)
    (fun hf => absurd hf (Set.infinite_range_of_injective hq.injective))
  have hall : Nat.nth (fun i => q i ∈ Set.range q) n = n :=
    Nat.nth_of_forall fun k _ => ⟨k, rfl⟩
  rw [← h, hall]

/-- **Corollary 15 (No bound on the price)**

> For every function $g\colon \mathbb{N}^+\to \mathbb{N}^+$ there is a permutation $c_P$ as in
> Theorem 13 on which every winning fixed walk $W$ has $T_W(x)>g(T_H(x))$ for infinitely many
> starts $x$.

Formal reading: for every `g : ℕ+ → ℕ+` there is a set `P` with the hypotheses of Theorem 13 such
that `H` wins on every start of `c_P` (Theorem 13(b), stated so that `T_H` is a genuine retrieval
time) and, for every fixed walk `W` that wins on every start of `c_P`, infinitely many starts `x`
have `T_W(x) > g(T_H(x))`. Here `g` is applied to `T_H(x)` read as a positive integer
(`toPNat'`), which is exact since `T_H(x) ≥ 1`: a winning strategy never guesses at time `0`.

Proof, as in the paper. Choose `p_1 = 9`, and then each `p_{j+1}` odd with
`p_{j+1} ≥ max {p_j + 4, g(p_j + 2)}` (`priceSeq`, `priceSeq_spec`); this `P` has the hypotheses of
Theorem 13, so `H` wins (`hoverThenMarch_wins_fast`). For the even start `x_j = p_j - 1`, the proof
of Theorem 13(b) gives `T_H(x_j) = p_j + 2`: the pair `{p_j - 1, p_j + 1}` is resolved at that time
and not before (`retrievalTime_hoverThenMarch_pred`). Since `p_1 = 9` and `p_{j+1} ≥ p_j + 4`,
`p_j ≥ 9 + 4(j - 1) = 4j + 5`, so `⌈x_j/4⌉ ≥ j + 1`, and Theorem 13(a) gives
`T_W(x_j) ≥ p_{j+1} + 1 > g(p_j + 2) = g(T_H(x_j))` (`fixed_walks_are_slow`, with
`nth_range_of_strictMono`). The starts `x_j` are distinct, so there are infinitely many.
-/
theorem no_bound_on_the_price (g : ℕ+ → ℕ+) :
    ∃ P : Set ℕ, P.Infinite ∧ (∀ p ∈ P, Odd p) ∧ (∀ p ∈ P, 5 ≤ p) ∧
      (∀ p ∈ P, ∀ q ∈ P, p < q → p + 4 ≤ q) ∧
      (∀ x : ℕ+, WinsOn (swapPerm P) (hoverThenMarch (swapPerm P)) x) ∧
      ∀ W : Strategy, IsFixedWalk W → (∀ x : ℕ+, WinsOn (swapPerm P) W x) →
        {x : ℕ+ | (g (retrievalTime (swapPerm P) (hoverThenMarch (swapPerm P)) x).toPNat' : ℕ) <
          retrievalTime (swapPerm P) W x}.Infinite := by
  -- the choice: `p_1 = 9`, each `p_{j+1}` odd with `p_{j+1} ≥ max {p_j + 4, g(p_j + 2)}`
  have hspec := priceSeq_spec g
  have hmono : StrictMono (priceSeq g) :=
    strictMono_nat_of_lt_succ fun n => by have := (hspec n).2.2.1; omega
  have hinf : (Set.range (priceSeq g)).Infinite := Set.infinite_range_of_injective hmono.injective
  have hodd : ∀ p ∈ Set.range (priceSeq g), Odd p := by
    rintro _ ⟨n, rfl⟩
    exact (hspec n).1
  have h5 : ∀ p ∈ Set.range (priceSeq g), 5 ≤ p := by
    rintro _ ⟨n, rfl⟩
    have := (hspec n).2.1
    omega
  have hgap : ∀ p ∈ Set.range (priceSeq g), ∀ q ∈ Set.range (priceSeq g), p < q → p + 4 ≤ q := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    have hab' : a < b := hmono.lt_iff_lt.mp hab
    have := hmono.monotone (show a + 1 ≤ b by omega)
    have := (hspec a).2.2.1
    omega
  refine ⟨Set.range (priceSeq g), hinf, hodd, h5, hgap,
    (hoverThenMarch_wins_fast _ hinf hodd h5 hgap).1, fun W hW hwin => ?_⟩
  -- the even starts `x_j = p_j - 1`, one for each `j`
  refine Set.infinite_of_injective_forall_mem (f := fun n => (priceSeq g n - 1).toPNat') ?_ ?_
  · intro a b hab
    have h := congrArg (fun n : ℕ+ => (n : ℕ)) hab
    have ha := (hspec a).2.1
    have hb := (hspec b).2.1
    simp only [PNat.toPNat'_coe (show 0 < priceSeq g a - 1 by omega),
      PNat.toPNat'_coe (show 0 < priceSeq g b - 1 by omega)] at h
    exact hmono.injective (by omega)
  · intro n
    obtain ⟨hoddn, hge, -, hg⟩ := hspec n
    have hx : ((priceSeq g n - 1).toPNat' : ℕ) = priceSeq g n - 1 := PNat.toPNat'_coe (by omega)
    -- `T_H(x_j) = p_j + 2`: the pair `{p_j - 1, p_j + 1}` is resolved at that time and not before
    have hTH := retrievalTime_hoverThenMarch_pred hodd h5 hgap (p := priceSeq g n) ⟨n, rfl⟩
    -- `⌈x_j/4⌉ ≥ j + 1`, and Theorem 13(a) gives `T_W(x_j) ≥ p_{j+1} + 1 > g(p_j + 2)`
    have hTW := fixed_walks_are_slow _ hinf hodd h5 hgap W hW hwin (priceSeq g n - 1).toPNat'
      (by rw [hx, Nat.even_iff]; have := Nat.odd_iff.mp hoddn; omega) (by rw [hx]; omega)
    rw [nth_range_of_strictMono hmono, hx, natCeil_div_four] at hTW
    have hle := hmono.monotone (show n + 1 ≤ (priceSeq g n - 1 + 3) / 4 - 1 by omega)
    simp only [Set.mem_ofPred_eq, hTH]
    omega

end TrolleyRetrieval
