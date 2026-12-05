/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib
public import TrolleyRetrieval.ChoosingRecords

/-!
# Section 8 of the paper, "Adapting once": Theorem 20

Theorem 20 (`adapting_once_is_enough`), compared, with the Challenge's statement, and the steps of
its proof, in the text's order.

* Before the first "Yes": the walk fixed in advance (`preYesMove`, with its displacements
  `preYesDisps` and its step `preYesTurns`), for any reports, those of a permutation or reports read
  from a list of labels; up to the time `t` it reads the positions `k ≤ 3t` only
  (`preYesDisps_congr`). Each move follows the step (`preYesMove_succ`, `preYesTurns_iff`); each
  march ends (`preYes_march_ends`), since a start below the debt reports "Yes" on a cell `n` with
  `c(n) ≤ n` (`report_of_low_label`), and such cells lie beyond every cell
  (`infinitely_many_low_labels`); and the displacement never becomes negative
  (`preYes_displacement_nonneg`).
* The first "Yes": every debt is reached (`preYes_debt_unbounded`), so every start reports "Yes"
  at some read of the walk (`exists_first_yes`), first at the time `firstYesTime`
  (`firstYesTime_spec`), and Bob does not guess before it (`not_singleton_of_no_yes`); the debt is
  then at least `2` (`report_one`, `two_le_preYes_debt`, `two_le_debt_first_yes`, which the formal
  proof does not need, since `preYes_ruled_out` holds at every debt). Every start `z ≤ δ - 3` has
  reported "Yes" before (`preYes_ruled_out`), so `S_τ` consists of starts `z ≥ δ - 2` and is finite
  (`consistentStarts_first_yes_ge`); its elements in increasing order are `firstYesStarts`.
* After the first "Yes", the search: the conditions on the records `m_2 < ⋯ < m_k`
  (`IsGoodRecordList`, with the planned displacements and debts `afterYesDisp`, `afterYesDebt` and
  `recordDebt`), checked list by list for the cells `n = 1, 2, …` in turn (`cellLists`,
  `listsEndingAt`, `goodRecordList`), so that the search ends once some list meets them
  (`mem_listsEndingAt`, `goodRecordList_spec`). Such lists exist (`exists_jumpRecords_spread`,
  `exists_goodRecordList`), so the search finds the records after the first "Yes"
  (`afterYesRecords`, `afterYesRecords_spec`), and none when `S_τ` has at most one start
  (`afterYesRecords_eq_nil`).
* After the first "Yes", the walk: the planned displacements and debts for the starts of `S_τ` and
  the records found (`afterYesPlanDisp`, `afterYesPlanDebt`); the walk for a first "Yes" at the time
  `τ` (`adaptOnceWalk`), the walk before the first "Yes" up to `τ` and the walk through the plan
  (Definition 8) after it; and the strategy (`adaptOnce`), which moves by the walk for the first
  "Yes" of its history (`adaptOnceMoves`) and guesses when `S_t` is a singleton.
* The trolley is isolated: the planned displacements and debts form a plan (`isPlan_afterYes`,
  through `even_afterYesDebt` and `isPlan_afterYesDisp`) that starts at the time `τ`
  (`planTime_afterYes_zero`), so the walk is at `D̂_i` at the time `T_i`, and its displacement never
  becomes negative (`displacement_adaptOnceWalk`); `T_i` is `c(m_i)` or `c(m_i) - 1`
  (`afterYes_time`), so Lemma 7 applies at `T_i` (`afterYes_observation`); and by the time `T_k`
  only the trolley's start is left in the walk's `S_t` (`adaptOnceStarts`,
  `afterYes_rivals_eliminated`).
* The play and the win: on the history of the play the strategy's moves are the walk's
  (`adaptOnceMoves_eq`), and the set that it computes is the play's `S_t`
  (`adaptOnce_consistentStarts`); Bob does not guess before the first "Yes", guesses at the first
  time after it at which `S_t` is a singleton, and is right (`adaptOnce_winsOn_of_singleton`), so
  the strategy wins on every start (`adaptOnce_wins`).
* The algorithm: the reports read from the labels (`labelReports`), with which the walk before the
  first "Yes" is the walk on `c` up to the time `t` once the list holds the first `3t` cells
  (`preYesDisps_labels`, `preYesMove_labels`); Lemma 17's answer on `S_τ` (`firstYesInput`,
  `answer_firstYesInput`); the search within the labels (`goodRecordListAt`, with
  `isGoodRecordListAt`), which finds the records once the list is long enough
  (`goodRecordListAt_labels`, `goodRecordListAt_afterYes`); the plan read from the labels
  (`afterYesPlanAt`, `afterYesPlanAt_labels`) and the moves, the interval found by a bounded search
  (`planMoveWithin`, `adaptOnceMoveAt`, `adaptOnceMoveAt_labels`); Lemma 17's answer on the history
  (`guessInputAt`, `adaptOnceInput`) and the action (`adaptOnceActionAt`). The algorithm
  (`adaptOnceRule`) answers every history (`adaptOnceRule_answers`) with the strategy's action
  (`adaptOnceRule_labels`), so it computes the strategy (`answer_adaptOnceRule`).
* The algorithm is computable when `G`, the algorithm that it runs for Lemma 17, is
  (`computable_adaptOnceRule`): before the first "Yes" its moves are a recursion on the time
  (`primrec_preYesDisps`, `primrec_preYesMove`); after it, `G` runs on initial segments of the
  labels, for the plan (`computable_afterYesPlanAt`) and for the guess, while the search
  (`primrec_goodRecordListAt`), the walk's moves (`primrec_adaptOnceMoveAt`) and the action
  (`primrec_code_adaptOnceActionAt`) are primitive recursive, through the bookkeeping of
  `TrolleyRetrieval.Computing`.
* Theorem 20, with an algorithm that Lemma 17 provides (`exists_isGuessAlgorithm`): the algorithm
  computes the strategy, which wins on every start of every permutation without an identity tail,
  and the strategy's moves (`adaptOnceMoves`) are the walk fixed in advance (`preYesMove`) until
  the first "Yes", and the walk for the time of that report (`adaptOnceWalk`) after it.
-/

@[expose] public section

namespace TrolleyRetrieval

/-! ## Before the first "Yes" -/

/-- The displacement `D_s` read from the list `[D_1, …, D_t]` of a walk's displacements, with
`D_0 = 0`. An entry beyond the list reads `0`, a placeholder on which no compared statement
relies. -/
def dispOfList (Ds : List ℤ) (s : ℕ) : ℤ :=
  if s = 0 then 0 else Ds.getD (s - 1) 0

/-- The step of the walk before the first "Yes" (the first paragraph of the proof of Theorem 20):
after the time `t` the walk steps left when it has been marching, its move at `t ≥ 1` a right step
(`D_t = D_{t-1} + 1`), and every start `z ≤ δ - 1`, for the debt `δ = t - D_t`, would have reported
"Yes" at some read `s ≤ t` so far, which rules it out; otherwise it steps right. Here `rep k s` is
the report at the time `s` of a start standing at the position `k`, and `D` gives the walk's
displacements, read at the times `s ≤ t` only (`preYesTurns_congr`); `preYesTurns_iff` says the
same with the starts as positive integers. -/
def preYesTurns (rep : ℤ → ℕ → Bool) (t : ℕ) (D : ℕ → ℤ) : Bool :=
  decide (1 ≤ t ∧ D t = D (t - 1) + 1 ∧
    ∀ z ∈ List.range' 1 (((t : ℤ) - D t).toNat - 1), ∃ s ∈ List.range' 1 t, rep ((z : ℤ) + D s) s)

/-- The displacements `[D_1, …, D_t]` of the walk before the first "Yes" (the first paragraph of the
proof of Theorem 20), for the reports `rep`: from `D_0 = 0`, it steps left after the time `s` when
`preYesTurns` says so, and right otherwise. So it takes the debts `δ = 0, 2, 4, …` in turn: at the
debt `δ` it marches, at least one right step, until every start `z ≤ δ - 1` would have reported
"Yes" at some read so far, and then it steps left, which raises the debt to `δ + 2`. -/
def preYesDisps (rep : ℤ → ℕ → Bool) : ℕ → List ℤ
  | 0 => []
  | t + 1 => preYesDisps rep t ++ [dispOfList (preYesDisps rep t) t +
      if preYesTurns rep t (dispOfList (preYesDisps rep t)) then -1 else 1]

/-- The move `d_t` at the time `t ≥ 1` of the walk before the first "Yes" (the first paragraph of
the proof of Theorem 20), for the reports `rep`: a left step when `preYesTurns` holds after the time
`t - 1`, and a right step otherwise (`preYesMove_succ`). On a permutation `c` the reports are
`report c`. The value `1` at `t = 0` is a placeholder on which no compared statement relies. -/
def preYesMove (rep : ℤ → ℕ → Bool) (t : ℕ) : ℤˣ :=
  if 1 ≤ t ∧ preYesTurns rep (t - 1) (dispOfList (preYesDisps rep (t - 1))) = true then -1 else 1

/-- The walk's list of displacements up to the time `t` has `t` entries. -/
theorem length_preYesDisps (rep : ℤ → ℕ → Bool) (t : ℕ) : (preYesDisps rep t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [preYesDisps, ih]

/-- An entry appended to a list of displacements leaves the earlier displacements unchanged. -/
theorem dispOfList_append_of_le {Ds : List ℤ} {x : ℤ} {s : ℕ} (hs : s ≤ Ds.length) :
    dispOfList (Ds ++ [x]) s = dispOfList Ds s := by
  unfold dispOfList
  split_ifs with h0
  · rfl
  · exact List.getD_append _ _ _ _ (by omega)

/-- The entry appended to a list of `t` displacements is the displacement at the time `t + 1`. -/
theorem dispOfList_append_succ {Ds : List ℤ} {x : ℤ} {s : ℕ} (hs : s = Ds.length + 1) :
    dispOfList (Ds ++ [x]) s = x := by
  unfold dispOfList
  rw [ite_eq_right (by omega), hs, Nat.add_sub_cancel, List.getD_append_right _ _ _ _ le_rfl,
    Nat.sub_self]
  rfl

/-- The list of displacements up to the time `t` holds the walk's displacements `D_s`, `s ≤ t`. -/
theorem dispOfList_preYesDisps (rep : ℤ → ℕ → Bool) {t s : ℕ} (hs : s ≤ t) :
    dispOfList (preYesDisps rep t) s = displacement (preYesMove rep) s := by
  induction t generalizing s with
  | zero =>
    obtain rfl : s = 0 := by omega
    simp [dispOfList, displacement_zero]
  | succ t ih =>
    have hlen := length_preYesDisps rep t
    rw [preYesDisps]
    rcases Nat.lt_or_ge s (t + 1) with hlt | hge
    · rw [dispOfList_append_of_le (by omega), ih (by omega)]
    · obtain rfl : s = t + 1 := by omega
      rw [dispOfList_append_succ (by omega), ih le_rfl, displacement_succ]
      congr 1
      unfold preYesMove
      rw [Nat.add_sub_cancel]
      by_cases hturn : preYesTurns rep t (dispOfList (preYesDisps rep t)) = true
      · rw [ite_eq_left hturn, ite_eq_left ⟨by omega, hturn⟩]
        simp
      · rw [ite_eq_right hturn, ite_eq_right fun h => hturn h.2]
        simp

/-- `preYesTurns` reads the displacements at the times `s ≤ t` only. -/
theorem preYesTurns_congr {rep : ℤ → ℕ → Bool} {t : ℕ} {D D' : ℕ → ℤ}
    (h : ∀ s ≤ t, D s = D' s) : preYesTurns rep t D = preYesTurns rep t D' := by
  unfold preYesTurns
  rw [decide_eq_decide, h t le_rfl, h (t - 1) (by omega)]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun z _ =>
    exists_congr fun s => and_congr_right fun hs => ?_
  rw [h s (by have := List.mem_range'_1.mp hs; omega)]

/-- `preYesTurns`, with the starts as positive integers: after the time `t ≥ 1`, at which the move
was a right step, every start `z < t - D_t` has reported "Yes" at some read `s ≤ t`. -/
theorem preYesTurns_iff {rep : ℤ → ℕ → Bool} {t : ℕ} {D : ℕ → ℤ} :
    preYesTurns rep t D = true ↔ 1 ≤ t ∧ D t = D (t - 1) + 1 ∧
      ∀ z : ℕ+, (z : ℤ) < t - D t → ∃ s, 1 ≤ s ∧ s ≤ t ∧ rep (z + D s) s = true := by
  unfold preYesTurns
  rw [decide_eq_true_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · obtain ⟨s, hs, hrep⟩ := h (z : ℕ) (List.mem_range'_1.mpr ⟨z.pos, by omega⟩)
    obtain ⟨hs1, hs2⟩ := List.mem_range'_1.mp hs
    exact ⟨s, hs1, by omega, hrep⟩
  · obtain ⟨hz1, hz2⟩ := List.mem_range'_1.mp hz
    obtain ⟨s, hs1, hst, hrep⟩ := h ⟨z, hz1⟩ (by simp only [PNat.mk_coe]; omega)
    exact ⟨s, List.mem_range'_1.mpr ⟨hs1, by omega⟩, hrep⟩

/-- The step of the walk before the first "Yes": the move at the time `t + 1` is a left step exactly
when `preYesTurns` holds for the walk's own displacements after the time `t`. -/
theorem preYesMove_succ (rep : ℤ → ℕ → Bool) (t : ℕ) :
    preYesMove rep (t + 1) =
      if preYesTurns rep t (displacement (preYesMove rep)) = true then -1 else 1 := by
  rw [preYesMove, Nat.add_sub_cancel, preYesTurns_congr (D' := displacement (preYesMove rep))
    fun s hs => dispOfList_preYesDisps rep hs]
  simp only [le_add_iff_nonneg_left, zero_le, true_and]

/-- For `t ≥ 1`, the displacement rose by `1` at the time `t` exactly when the move at `t` was a
right step. -/
theorem displacement_eq_add_one_iff {d : ℕ → ℤˣ} {t : ℕ} (ht : 1 ≤ t) :
    displacement d t = displacement d (t - 1) + 1 ↔ d t = 1 := by
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_sub_cancel, displacement_succ, add_right_inj, Units.val_eq_one]

/-- The walk before the first "Yes" up to the time `t` reads the reports at the positions `k ≤ 3t`
only, so on a permutation it is computed from the labels of the first `3t` cells (the first
paragraph of the proof of Theorem 20: "Whether a start `z` reports "Yes" at the time `t` depends
only on `c(z+D_t)`, so it is computed from the labels"). After the time `s < t` it reads the starts
`z ≤ δ_s - 1 ≤ 2s - 1` on the cells `z + D_r ≤ 3s - 1`, since `|D_r| ≤ r ≤ s`
(`abs_displacement_le`). -/
theorem preYesDisps_congr {rep rep' : ℤ → ℕ → Bool} {t : ℕ}
    (h : ∀ k : ℤ, k ≤ 3 * (t : ℤ) → ∀ s, rep k s = rep' k s) :
    preYesDisps rep t = preYesDisps rep' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hDs := ih fun k hk s => h k (by omega) s
    -- the step after the time `t` reads the same reports
    have hturn : preYesTurns rep t (dispOfList (preYesDisps rep' t)) =
        preYesTurns rep' t (dispOfList (preYesDisps rep' t)) := by
      rw [preYesTurns_congr (D' := displacement (preYesMove rep')) fun s hs =>
          dispOfList_preYesDisps rep' hs,
        preYesTurns_congr (D' := displacement (preYesMove rep')) fun s hs =>
          dispOfList_preYesDisps rep' hs]
      unfold preYesTurns
      rw [decide_eq_decide]
      refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun z hz =>
        exists_congr fun s => and_congr_right fun hs => ?_
      have hz' := List.mem_range'_1.mp hz
      have hs' := List.mem_range'_1.mp hs
      have hlt := abs_displacement_le (preYesMove rep') t
      have hls := abs_displacement_le (preYesMove rep') s
      rw [abs_le] at hlt hls
      rw [h ((z : ℤ) + displacement (preYesMove rep') s) (by omega) s]
    rw [preYesDisps, preYesDisps, hDs, hturn]

/-- The second step of the first paragraph of the proof of Theorem 20: a start `z` below the debt
`δ_t = t - D_t` reads at the time `t = D_t + δ_t` the cell `n = z + D_t`, which is below `t`; so it
reports "Yes" if `c(n) ≤ n`. -/
theorem report_of_low_label (c : Equiv.Perm ℕ+) {d : ℕ → ℤˣ} {t : ℕ} {z n : ℕ+}
    (hz : (z : ℤ) < debt d t) (hn : (n : ℤ) = z + displacement d t) (hcn : (c n : ℕ) ≤ n) :
    report c (z + displacement d t) t = true := by
  rw [← hn, report_coe, decide_eq_true_eq]
  unfold debt at hz
  omega

/-- The last step of the first paragraph of the proof of Theorem 20 ("Indeed, …"): beyond every cell
`n₀ ≥ 1` some cell `n` has `c(n) ≤ n`, so infinitely many cells do. If `c(n) > n` for all `n ≥ n₀`,
the `n₀` labels `1, …, n₀` would all have to lie on the `n₀ - 1` cells before `n₀`: exactly `n₀`
cells carry a label below `n₀ + 1` (`encard_labels_lt`), and none of them is a cell `n ≥ n₀`. -/
theorem infinitely_many_low_labels (c : Equiv.Perm ℕ+) {n₀ : ℕ} (h₀ : 1 ≤ n₀) :
    ∃ n : ℕ+, n₀ ≤ (n : ℕ) ∧ (c n : ℕ) ≤ n := by
  by_contra hcon
  push Not at hcon
  -- the cells with a label at most `n₀` lie before `n₀`
  have hsub : {n : ℕ+ | (c n : ℕ) < n₀ + 1} ⊆ {n : ℕ+ | (n : ℕ) < n₀} := by
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn ⊢
    by_contra hge
    have := hcon n (by omega)
    omega
  -- and there are `n₀ - 1` cells before `n₀`
  have hbefore : {n : ℕ+ | (n : ℕ) < n₀}.encard = (n₀ - 1 : ℕ) := by
    have himg : ((↑) : ℕ+ → ℕ) '' {n : ℕ+ | (n : ℕ) < n₀} = ↑(Finset.Ico 1 n₀) := by
      ext m
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k.pos, hk⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨m, h1⟩, h2, rfl⟩
    rw [← PNat.coe_injective.encard_image, himg, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]
  have hcard := Set.encard_le_encard hsub
  rw [encard_labels_lt, hbefore, Nat.add_sub_cancel] at hcard
  have := ENat.natCast_le_natCast.mp hcard
  omega

/-- Each march ends (the first paragraph of the proof of Theorem 20): after every time `t₀`, the
walk before the first "Yes" on `c` steps left at some time `t + 1`, `t ≥ t₀`. Suppose that it kept
marching from `t₀` on, at the debt `δ`. Every start `z ≤ δ - 1` would report "Yes" within finitely
many of its steps: it reads at the time `t = D_t + δ` the cell `z + D_t`, one cell further right at
each step, so it reaches a cell `n` with `c(n) ≤ n` (`infinitely_many_low_labels`), where it
reports "Yes" (`report_of_low_label`). These starts are finitely many, so after some time all of
them have reported "Yes", and the walk steps left: a contradiction. -/
theorem preYes_march_ends (c : Equiv.Perm ℕ+) (t₀ : ℕ) :
    ∃ t, t₀ ≤ t ∧ preYesMove (report c) (t + 1) = -1 := by
  by_contra hcon
  push Not at hcon
  -- the walk marches from the time `t₀ + 1` on
  have hright : ∀ t, t₀ < t → preYesMove (report c) t = 1 := by
    intro t ht
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rcases Int.units_eq_one_or (preYesMove (report c) (t + 1)) with h | h
    · exact h
    · exact absurd h (hcon t (by omega))
  -- at the debt `δ` of the time `t₀ + 1`
  have hdebt : ∀ t, t₀ + 1 ≤ t →
      debt (preYesMove (report c)) t = debt (preYesMove (report c)) (t₀ + 1) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [(debt_nonneg_even_monotone (preYesMove (report c))).2.1 t (hright (t + 1) (by omega)),
        ih]
  -- every start `z ≤ δ - 1` reports "Yes" at some read
  have hyes : ∀ z : ℕ+, (z : ℤ) < debt (preYesMove (report c)) (t₀ + 1) →
      ∃ s, 1 ≤ s ∧ report c (z + displacement (preYesMove (report c)) s) s = true := by
    intro z hz
    have hδ0 := ((debt_nonneg_even_monotone (preYesMove (report c))).1 (t₀ + 1)).1
    have hδdef : debt (preYesMove (report c)) (t₀ + 1) =
        ((t₀ + 1 : ℕ) : ℤ) - displacement (preYesMove (report c)) (t₀ + 1) := rfl
    -- it reaches a cell `n ≥ z + D_{t₀+1}` with `c(n) ≤ n`
    obtain ⟨n, hn, hcn⟩ := infinitely_many_low_labels c
      (n₀ := (z : ℕ) + (displacement (preYesMove (report c)) (t₀ + 1)).toNat)
      (by have := z.pos; omega)
    -- and reads it at the time `s = n - z + δ`
    have hs : t₀ + 1 ≤ (n : ℕ) - z + (debt (preYesMove (report c)) (t₀ + 1)).toNat := by omega
    have hδs := hdebt _ hs
    have hDs : displacement (preYesMove (report c))
        ((n : ℕ) - z + (debt (preYesMove (report c)) (t₀ + 1)).toNat) = (n : ℤ) - z := by
      have : debt (preYesMove (report c))
          ((n : ℕ) - z + (debt (preYesMove (report c)) (t₀ + 1)).toNat) =
          (((n : ℕ) - z + (debt (preYesMove (report c)) (t₀ + 1)).toNat : ℕ) : ℤ) -
            displacement (preYesMove (report c))
              ((n : ℕ) - z + (debt (preYesMove (report c)) (t₀ + 1)).toNat) := rfl
      omega
    refine ⟨(n : ℕ) - z + (debt (preYesMove (report c)) (t₀ + 1)).toNat, by omega, ?_⟩
    exact report_of_low_label c (by rw [hδs]; exact hz) (by rw [hDs]; ring) hcn
  -- these starts are finitely many, so after some time `T ≥ t₀ + 1` all of them have reported "Yes"
  have hfin : {z : ℕ+ | (z : ℤ) < debt (preYesMove (report c)) (t₀ + 1)}.Finite := by
    refine (Set.Finite.preimage (f := ((↑) : ℕ+ → ℕ)) (fun a _ b _ hab => PNat.coe_injective hab)
      (Set.finite_lt_nat (debt (preYesMove (report c)) (t₀ + 1)).toNat)).subset fun z hz => ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    omega
  have hev : ∀ᶠ T in Filter.atTop, ∀ z ∈ {z : ℕ+ | (z : ℤ) < debt (preYesMove (report c)) (t₀ + 1)},
      ∃ s, 1 ≤ s ∧ s ≤ T ∧ report c (z + displacement (preYesMove (report c)) s) s = true :=
    (Set.Finite.eventually_all hfin).mpr fun z hz => by
      obtain ⟨s, hs1, hs⟩ := hyes z hz
      exact Filter.eventually_atTop.mpr ⟨s, fun T hT => ⟨s, hs1, hT, hs⟩⟩
  obtain ⟨T, hT, hTt⟩ := (hev.and (Filter.eventually_ge_atTop (t₀ + 1))).exists
  -- so the walk steps left after the time `T`
  have hturn : preYesTurns (report c) T (displacement (preYesMove (report c))) = true :=
    preYesTurns_iff.mpr ⟨by omega,
      (displacement_eq_add_one_iff (by omega)).mpr (hright T (by omega)), fun z hz =>
        hT z (by simp only [Set.mem_ofPred_eq]; rw [← hdebt T hTt]; exact hz)⟩
  exact hcon T (by omega) (by rw [preYesMove_succ, ite_eq_left hturn])

/-- The last sentence of the first paragraph of the proof of Theorem 20: every left step of the walk
before the first "Yes" follows a right step of the same march, so its displacement never becomes
negative; after a right step it is at least `1`. -/
theorem preYes_displacement_nonneg (rep : ℤ → ℕ → Bool) (t : ℕ) :
    0 ≤ displacement (preYesMove rep) t ∧
      (1 ≤ t → preYesMove rep t = 1 → 1 ≤ displacement (preYesMove rep) t) := by
  induction t with
  | zero => simp [displacement_zero]
  | succ t ih =>
    obtain ⟨ih0, ih1⟩ := ih
    rw [displacement_succ]
    by_cases hturn : preYesTurns rep t (displacement (preYesMove rep)) = true
    · -- a left step, which follows a right step of the march
      have hleft : preYesMove rep (t + 1) = -1 := by rw [preYesMove_succ, ite_eq_left hturn]
      obtain ⟨ht1, hright, -⟩ := preYesTurns_iff.mp hturn
      have h1 := ih1 ht1 ((displacement_eq_add_one_iff ht1).mp hright)
      rw [hleft]
      exact ⟨by simp only [Units.val_neg, Units.val_one]; omega, fun _ h => absurd h (by decide)⟩
    · have hright : preYesMove rep (t + 1) = 1 := by rw [preYesMove_succ, ite_eq_right hturn]
      rw [hright]
      simp only [Units.val_one]
      exact ⟨by omega, fun _ _ => by omega⟩

/-! ## The first "Yes" -/

/-- Every debt is reached by the walk before the first "Yes" on `c`: the debt rises by `2` at each
left step, and every march ends (`preYes_march_ends`). -/
theorem preYes_debt_unbounded (c : Equiv.Perm ℕ+) (k : ℕ) :
    ∃ t, 2 * (k : ℤ) ≤ debt (preYesMove (report c)) t := by
  induction k with
  | zero => exact ⟨0, by simp [debt, displacement_zero]⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', htt', hleft⟩ := preYes_march_ends c t
    have h1 := (debt_nonneg_even_monotone (preYesMove (report c))).2.2.1 t' hleft
    have h2 := (debt_nonneg_even_monotone (preYesMove (report c))).2.2.2 htt'
    exact ⟨t' + 1, by push_cast; omega⟩

/-- The first step of the second paragraph of the proof of Theorem 20: every start `x` reports "Yes"
at some read of the walk before the first "Yes" on `c`. Once the debt `δ` is at least `x + 1`
(`preYes_debt_unbounded`), `x` is one of the starts `z ≤ δ - 1`, so it reports "Yes" during that
march at the latest: the march ends (`preYes_march_ends`) only once every such start has reported
"Yes". -/
theorem exists_first_yes (c : Equiv.Perm ℕ+) (x : ℕ+) :
    ∃ s, 1 ≤ s ∧ report c (x + displacement (preYesMove (report c)) s) s = true := by
  obtain ⟨t₀, ht₀⟩ := preYes_debt_unbounded c x
  obtain ⟨t, htt₀, hleft⟩ := preYes_march_ends c t₀
  have hturn : preYesTurns (report c) t (displacement (preYesMove (report c))) = true := by
    by_contra h
    rw [preYesMove_succ, ite_eq_right h] at hleft
    exact absurd hleft (by decide)
  obtain ⟨-, -, hall⟩ := preYesTurns_iff.mp hturn
  have hmono := (debt_nonneg_even_monotone (preYesMove (report c))).2.2.2 htt₀
  obtain ⟨s, hs1, -, hs⟩ := hall x (by unfold debt at ht₀ hmono; have := x.pos; omega)
  exact ⟨s, hs1, hs⟩

/-- The time `τ` of the first "Yes" of the start `x` (the second paragraph of the proof of
Theorem 20), for the walk before the first "Yes" on `c`: the first time `s ≥ 1` at which `x`
reports "Yes", which exists (`exists_first_yes`). -/
noncomputable def firstYesTime (c : Equiv.Perm ℕ+) (x : ℕ+) : ℕ :=
  Nat.find (exists_first_yes c x)

/-- At the time `τ = firstYesTime c x` the start `x` reports "Yes", and at every earlier time
`s ≥ 1`, "No". -/
theorem firstYesTime_spec (c : Equiv.Perm ℕ+) (x : ℕ+) :
    1 ≤ firstYesTime c x ∧
      report c (x + displacement (preYesMove (report c)) (firstYesTime c x)) (firstYesTime c x) =
        true ∧
      ∀ s, 1 ≤ s → s < firstYesTime c x →
        report c (x + displacement (preYesMove (report c)) s) s = false := by
  obtain ⟨h1, h2⟩ := Nat.find_spec (exists_first_yes c x)
  refine ⟨h1, h2, fun s hs1 hs => ?_⟩
  have := Nat.find_min (exists_first_yes c x) hs
  simp only [not_and, Bool.not_eq_true] at this
  exact this hs1

/-- Before the first "Yes", Bob does not guess (a step that the proof of Theorem 20 does not write;
the text states it after Lemma 17: "After `t` reports "No", `S_t` is infinite, so Bob's action is
not a guess"): while every report is "No", `S_t` is infinite (the first step of the proof of
Lemma 17, `consistentStarts_infinite_of_no_yes`), so it is not a singleton. -/
theorem not_singleton_of_no_yes (c : Equiv.Perm ℕ+) (D : ℕ → ℤ) (ρ : ℕ → Bool) (t : ℕ)
    (hno : ∀ s, 1 ≤ s → s ≤ t → ρ s = false) : ¬ ∃ z, consistentStarts c D ρ t = {z} := by
  rintro ⟨z, hz⟩
  have hinf := consistentStarts_infinite_of_no_yes c D ρ t hno
  rw [hz] at hinf
  exact hinf (Set.finite_singleton z)

/-- No start reports "Yes" at the time `1`, since no label is below `1`. -/
theorem report_one (c : Equiv.Perm ℕ+) (k : ℤ) : report c k 1 = false := by
  unfold report
  rw [decide_eq_false_iff_not]
  rintro ⟨n, -, hn⟩
  have := (c n).pos
  omega

/-- The debt of the walk before the first "Yes" is at least `2` from the time `2` on: at the debt
`0` no start is below the debt, so the march is one right step, at the time `1`, and the walk steps
left at the time `2`. -/
theorem two_le_preYes_debt (rep : ℤ → ℕ → Bool) {t : ℕ} (ht : 2 ≤ t) :
    2 ≤ debt (preYesMove rep) t := by
  have h1 : preYesMove rep 1 = 1 := by simp [preYesMove, preYesTurns]
  have hD1 : displacement (preYesMove rep) 1 = 1 := by simp [displacement, h1]
  have hturn : preYesTurns rep 1 (displacement (preYesMove rep)) = true := by
    refine preYesTurns_iff.mpr ⟨le_rfl, by simp [hD1, displacement_zero], fun z hz => ?_⟩
    rw [hD1] at hz
    have := z.pos
    omega
  have h2 : preYesMove rep 2 = -1 := by rw [preYesMove_succ, ite_eq_left hturn]
  have hD2 : displacement (preYesMove rep) 2 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, displacement_succ, hD1, h2]
    simp
  have hdebt2 : debt (preYesMove rep) 2 = 2 := by
    unfold debt
    rw [hD2]
    rfl
  exact hdebt2 ▸ (debt_nonneg_even_monotone (preYesMove rep)).2.2.2 ht

/-- The second step of the second paragraph of the proof of Theorem 20: the first "Yes" of `x`
comes at the time `τ ≥ 2`, since no start reports "Yes" at the time `1` (`report_one`), and the
debt `δ` then is at least `2`, since the only read at the debt `0` is at the time `1`
(`two_le_preYes_debt`). The proof of Theorem 20 does not use it: its next step, `preYes_ruled_out`,
holds at every debt. -/
theorem two_le_debt_first_yes (c : Equiv.Perm ℕ+) (x : ℕ+) :
    2 ≤ firstYesTime c x ∧ 2 ≤ debt (preYesMove (report c)) (firstYesTime c x) := by
  obtain ⟨h1, hyes, -⟩ := firstYesTime_spec c x
  have h2 : 2 ≤ firstYesTime c x := by
    by_contra hlt
    rw [show firstYesTime c x = 1 by omega, report_one] at hyes
    exact absurd hyes (by decide)
  exact ⟨h2, two_le_preYes_debt (report c) h2⟩

/-- The third step of the second paragraph of the proof of Theorem 20: at every time `t`, every
start `z ≤ δ_t - 3` has reported "Yes" at some read before `t`. The debt rose to `δ_t` only after
the march at the debt `δ_t - 2` had ended, which happens once every start `z ≤ δ_t - 3` would have
reported "Yes" at some read so far (`preYesTurns_iff`); a right step leaves the debt unchanged. -/
theorem preYes_ruled_out (rep : ℤ → ℕ → Bool) (t : ℕ) (z : ℕ+)
    (hz : (z : ℤ) + 2 < debt (preYesMove rep) t) :
    ∃ s, 1 ≤ s ∧ s < t ∧ rep (z + displacement (preYesMove rep) s) s = true := by
  induction t with
  | zero =>
    unfold debt at hz
    rw [displacement_zero] at hz
    omega
  | succ t ih =>
    by_cases hturn : preYesTurns rep t (displacement (preYesMove rep)) = true
    · -- the debt rose after the time `t`: the march at the debt `δ_t` had ended
      have hleft : preYesMove rep (t + 1) = -1 := by rw [preYesMove_succ, ite_eq_left hturn]
      rw [(debt_nonneg_even_monotone (preYesMove rep)).2.2.1 t hleft] at hz
      obtain ⟨-, -, hall⟩ := preYesTurns_iff.mp hturn
      obtain ⟨s, hs1, hst, hs⟩ := hall z (by unfold debt at hz; omega)
      exact ⟨s, hs1, by omega, hs⟩
    · -- a right step leaves the debt unchanged
      have hright : preYesMove rep (t + 1) = 1 := by rw [preYesMove_succ, ite_eq_right hturn]
      rw [(debt_nonneg_even_monotone (preYesMove rep)).2.1 t hright] at hz
      obtain ⟨s, hs1, hst, hs⟩ := ih hz
      exact ⟨s, hs1, by omega, hs⟩

/-- The end of the second paragraph of the proof of Theorem 20, for reports that are "No" before the
time `τ ≥ 1` and "Yes" at `τ`, as at the first "Yes" of the trolley: with `δ` the debt of the walk
before the first "Yes" on `c` at `τ`, every start `z ≤ δ - 3` reported "Yes" at some read before `τ`
(`preYes_ruled_out`), when the reports were "No", so it has left. So `S_τ` consists of starts
`z ≥ δ - 2`, and by clock finiteness it is finite (Proposition 5, `clock_finiteness`). -/
theorem consistentStarts_first_yes_ge (c : Equiv.Perm ℕ+) {ρ : ℕ → Bool} {τ : ℕ} (hτ : 1 ≤ τ)
    (hno : ∀ s, 1 ≤ s → s < τ → ρ s = false) (hyes : ρ τ = true) :
    (∀ z ∈ consistentStarts c (displacement (preYesMove (report c))) ρ τ,
      debt (preYesMove (report c)) τ ≤ (z : ℤ) + 2) ∧
    (consistentStarts c (displacement (preYesMove (report c))) ρ τ).Finite := by
  refine ⟨fun z hz => ?_, (clock_finiteness c _ ρ τ hτ hyes).2 τ le_rfl⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs1, hsτ, hs⟩ := preYes_ruled_out (report c) τ z hlt
  have h := (hz s hs1 hsτ.le).2
  rw [hs, hno s hs1 hsτ] at h
  exact absurd h (by decide)

open Classical in
/-- The starts `y_1 < ⋯ < y_k` of `S_τ` (the second paragraph of the proof of Theorem 20: "Lemma 17
computes it as `S_τ = {y_1 < ⋯ < y_k}`"), for the walk before the first "Yes" on `c` and the reports
of a first "Yes" at the time `τ` ("No" before `τ`, "Yes" at `τ`): the elements of `S_τ`, finite for
`τ ≥ 1` (`consistentStarts_first_yes_ge`), in increasing order, as Lemma 17's answer lists them. The
value `[]` for `τ = 0`, where `S_0` is the set of all starts, is a placeholder on which no compared
statement relies. -/
noncomputable def firstYesStarts (c : Equiv.Perm ℕ+) (τ : ℕ) : List ℕ+ :=
  if h : (consistentStarts c (displacement (preYesMove (report c))) (fun s => decide (s = τ))
      τ).Finite then h.toFinset.sort else []

/-- For `τ ≥ 1`, `firstYesStarts c τ` lists the elements of `S_τ` in increasing order. -/
theorem firstYesStarts_spec (c : Equiv.Perm ℕ+) {τ : ℕ} (hτ : 1 ≤ τ) :
    (firstYesStarts c τ).Pairwise (· < ·) ∧ ∀ z, z ∈ firstYesStarts c τ ↔
      z ∈ consistentStarts c (displacement (preYesMove (report c))) (fun s => decide (s = τ))
        τ := by
  have hfin := (consistentStarts_first_yes_ge c (ρ := fun s => decide (s = τ)) hτ
    (fun s _ hs => by simp only [decide_eq_false_iff_not]; omega) (by simp)).2
  unfold firstYesStarts
  rw [dite_eq_left hfin]
  exact ⟨(Finset.sortedLT_sort _).pairwise, fun z => by
    simp only [Finset.mem_sort, Set.Finite.mem_toFinset]⟩

/-! ## After the first "Yes": the search -/

/-- The debt `δ̂ = 2⌊(A(m) + y)/2⌋` of the record `m` for the start `y` (the third paragraph of the
proof of Theorem 20), the even one of `A(m) + y` and `A(m) + y - 1`, as in Definition 8. -/
def recordDebt (c : Equiv.Perm ℕ+) (m y : ℕ+) : ℕ :=
  2 * ((height c m + y).toNat / 2)

/-- The planned displacements of the walk after the first "Yes" (the third and fourth paragraphs of
the proof of Theorem 20), for the starts `ys = [y_1, …, y_k]` and the records `ms = [m_2, …, m_k]`:
`D̂_1 := D_τ` at the index `0`, and `D̂_i = m_i - y_i` at the index `i - 1`, for `i = 2, …, k`;
subtraction in `ℕ`, exact when `m_i ≥ y_i`, as in a good list, whose planned displacements increase
from `D_τ` (`IsGoodRecordList`). Beyond, where no move is planned, the displacement grows by one
step at each index. -/
def afterYesDisp (Dτ : ℕ) (ys ms : List ℕ+) : ℕ → ℕ
  | 0 => Dτ
  | j + 1 => if j < ms.length then (ms.getD j 1 : ℕ) - ys.getD (j + 1) 1
      else afterYesDisp Dτ ys ms j + 1

/-- The planned debts of the walk after the first "Yes" (the third and fourth paragraphs of the
proof of Theorem 20): `δ̂_1 := δ` at the index `0`, and `δ̂_i = recordDebt c m_i y_i` at the index
`i - 1`, for `i = 2, …, k`. Beyond, where no move is planned, the debt stays. -/
def afterYesDebt (c : Equiv.Perm ℕ+) (δ : ℕ) (ys ms : List ℕ+) : ℕ → ℕ
  | 0 => δ
  | j + 1 => if j < ms.length then recordDebt c (ms.getD j 1) (ys.getD (j + 1) 1)
      else afterYesDebt c δ ys ms j

/-- The conditions of the search (the third paragraph of the proof of Theorem 20: "jump records
`m_2 < ⋯ < m_k` such that `D_τ < D̂_2 < ⋯ < D̂_k` and `δ ≤ δ̂_2 ≤ ⋯ ≤ δ̂_k`"), on a list `ms` with
one record for each start of `ys = [y_1, …, y_k]` but the first; `D̂_i` and `δ̂_i` are the planned
displacements and debts (`afterYesDisp`, `afterYesDebt`). -/
def IsGoodRecordList (c : Equiv.Perm ℕ+) (Dτ δ : ℕ) (ys ms : List ℕ+) : Prop :=
  ms.length + 1 = ys.length ∧ (∀ m ∈ ms, IsJumpRecord c m) ∧ ms.Pairwise (· < ·) ∧
    ∀ j, 1 ≤ j → j ≤ ms.length → afterYesDisp Dτ ys ms (j - 1) < afterYesDisp Dτ ys ms j ∧
      afterYesDebt c δ ys ms (j - 1) ≤ afterYesDebt c δ ys ms j

/-- All lists of `L` cells among the cells `1, …, n`, one cell appended at a time: the enumeration
of the search (`listsEndingAt`). -/
def cellLists (n : ℕ) : ℕ → List (List ℕ+)
  | 0 => [[]]
  | L + 1 => (cellLists n L).flatMap fun l => (List.range n).map fun i => l ++ [i.succPNat]

/-- The lists that `cellLists n L` enumerates are the lists of `L` cells among `1, …, n`. -/
theorem mem_cellLists {n L : ℕ} {l : List ℕ+} :
    l ∈ cellLists n L ↔ l.length = L ∧ ∀ m ∈ l, (m : ℕ) ≤ n := by
  induction L generalizing l with
  | zero =>
    simp only [cellLists, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h => ⟨h, by simp [h]⟩, fun h => h.1⟩
  | succ L ih =>
    simp only [cellLists, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨l', hl', i, hi, rfl⟩
      obtain ⟨hlen, hle⟩ := ih.mp hl'
      refine ⟨by simp [hlen], fun m hm => ?_⟩
      rcases List.mem_append.mp hm with h | h
      · exact hle m h
      · rw [List.mem_singleton] at h
        rw [h, Nat.succPNat_coe]
        omega
    · rintro ⟨hlen, hle⟩
      have hne : l ≠ [] := by
        rintro rfl
        simp at hlen
      refine ⟨l.dropLast, ih.mpr ⟨by simp [hlen], fun m hm => hle m (List.mem_of_mem_dropLast hm)⟩,
        (l.getLast hne : ℕ) - 1, ?_, ?_⟩
      · have := hle _ (List.getLast_mem hne)
        have := (l.getLast hne).pos
        omega
      · rw [succPNat_sub_one]
        exact List.dropLast_append_getLast hne

/-- The lists `[m_2, …, m_k]` of `L ≥ 1` cells that end at the cell `n`, `m_k = n` (the third
paragraph of the proof of Theorem 20): the lists of `L - 1` cells among `1, …, n - 1`
(`cellLists`), followed by `n`; for `L = 0`, subtraction in `ℕ` gives `[[n]]`, as for `L = 1`. Only
finitely many lists end at each cell. -/
def listsEndingAt (L : ℕ) (n : ℕ+) : List (List ℕ+) :=
  (cellLists ((n : ℕ) - 1) (L - 1)).map fun l => l ++ [n]

/-- An increasing list of cells is among the lists that end at its last cell ("every list is reached
after finitely many checks"). -/
theorem mem_listsEndingAt {ms : List ℕ+} (hne : ms ≠ []) (hms : ms.Pairwise (· < ·)) :
    ms ∈ listsEndingAt ms.length (ms.getLast hne) := by
  have hlt : ∀ m ∈ ms.dropLast, m < ms.getLast hne := by
    have h := hms
    rw [← List.dropLast_append_getLast hne, List.pairwise_append] at h
    exact fun m hm => h.2.2 m hm _ (List.mem_singleton_self _)
  refine List.mem_map.mpr ⟨ms.dropLast, mem_cellLists.mpr ⟨by simp, fun m hm => ?_⟩,
    List.dropLast_append_getLast hne⟩
  have := (PNat.coe_lt_coe _ _).mpr (hlt m hm)
  omega

open Classical in
/-- The search of the proof of Theorem 20 (its third paragraph): "The algorithm takes the cells
`n = 1, 2, …` in turn and checks every list that ends at the cell `n`, that is, with `m_k = n`".
For the least cell `n` at which some list of `k - 1` records ending at `n` meets the conditions
(`IsGoodRecordList`), the first such list in the enumeration (`listsEndingAt`). When no records are
needed (`k ≤ 1`), the list is `[]`. When no list meets the conditions, `[]` is a placeholder on
which no compared statement relies; such lists exist when `c` has no identity tail, `k ≥ 2`, the
starts `y_1 < ⋯ < y_k` are at least `δ - 2` and `δ` is even, as after a first "Yes"
(`exists_goodRecordList`, `afterYesRecords_spec`). -/
noncomputable def goodRecordList (c : Equiv.Perm ℕ+) (Dτ δ : ℕ) (ys : List ℕ+) : List ℕ+ :=
  if h : 2 ≤ ys.length ∧
      ∃ n : ℕ+, ∃ l ∈ listsEndingAt (ys.length - 1) n, IsGoodRecordList c Dτ δ ys l then
    ((listsEndingAt (ys.length - 1) (PNat.find h.2)).find? fun l =>
      decide (IsGoodRecordList c Dτ δ ys l)).getD []
  else []

/-- The search ends if some list meets the conditions (the third paragraph of the proof of
Theorem 20: "Only finitely many lists end at each cell, so every list is reached after finitely many
checks, and the search ends if some list meets the inequalities"): it then finds a list that meets
them. -/
theorem goodRecordList_spec (c : Equiv.Perm ℕ+) {Dτ δ : ℕ} {ys : List ℕ+} (hk : 2 ≤ ys.length)
    (hex : ∃ ms, IsGoodRecordList c Dτ δ ys ms) :
    IsGoodRecordList c Dτ δ ys (goodRecordList c Dτ δ ys) := by
  classical
  -- a good list ends at its last cell, so some cell has a good list ending there
  obtain ⟨ms, hgood⟩ := hex
  have hne : ms ≠ [] := by
    rintro rfl
    have := hgood.1
    simp at this
    omega
  have hn : ∃ n : ℕ+, ∃ l ∈ listsEndingAt (ys.length - 1) n, IsGoodRecordList c Dτ δ ys l :=
    ⟨ms.getLast hne, ms, by
      rw [← hgood.1, Nat.add_sub_cancel]
      exact mem_listsEndingAt hne hgood.2.2.1, hgood⟩
  unfold goodRecordList
  rw [dite_eq_left ⟨hk, hn⟩]
  -- at the least such cell, the first good list of the enumeration
  obtain ⟨l, hl, hlgood⟩ := PNat.find_spec hn
  have hsome : ((listsEndingAt (ys.length - 1) (PNat.find hn)).find? fun l =>
      decide (IsGoodRecordList c Dτ δ ys l)).isSome :=
    List.find?_isSome.mpr ⟨l, hl, decide_eq_true hlgood⟩
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp hsome
  rw [hl', Option.getD_some]
  have h := List.find?_some hl'
  exact of_decide_eq_true h

/-- The step "In either case there are jump records `m_2 < ⋯ < m_k` whose heights never decrease,
as far to the right and as far apart as we like" of the proof of Theorem 20, for `c` without an
identity tail: for every number `L` of records, cell `B` and gap `G`, there are `L` jump records at
or beyond `B`, each at least `G` beyond the previous one, whose heights never decrease. There are
infinitely many jump records (Lemma 6), so either some height is attained by infinitely many of them
or the heights are unbounded (`exists_isRightNumber`): the records are taken one after another, all
of that height in the first case (`exists_isJumpRecord_height_eq`), each at least as high as the
previous one in the second (`exists_isJumpRecord_height_ge`). -/
theorem exists_jumpRecords_spread (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) (L B G : ℕ) :
    ∃ ms : List ℕ+, ms.length = L ∧ (∀ m ∈ ms, IsJumpRecord c m ∧ B ≤ (m : ℕ)) ∧
      ∀ i, i + 1 < ms.length → (ms.getD i 1 : ℕ) + G ≤ ms.getD (i + 1) 1 ∧
        height c (ms.getD i 1) ≤ height c (ms.getD (i + 1) 1) := by
  obtain ⟨k, hk⟩ := exists_isRightNumber c hc
  -- beyond any cell, a further jump record, at least as high as the case allows
  have hnext : ∀ (B : ℕ) (a : ℤ), (k = 0 ∨ a = k) →
      ∃ q : ℕ+, IsJumpRecord c q ∧ a ≤ height c q ∧ B ≤ (q : ℕ) ∧ (k = 0 ∨ height c q = k) := by
    intro B a ha
    rcases hk with ⟨rfl, hub⟩ | ⟨hk1, hinf⟩
    · obtain ⟨q, hq, hqa, hqB⟩ := exists_isJumpRecord_height_ge hub B a
      exact ⟨q, hq, hqa, hqB, Or.inl rfl⟩
    · obtain ⟨q, hq, hqk, hqB⟩ := exists_isJumpRecord_height_eq hinf B
      rcases ha with h0 | ha
      · omega
      · exact ⟨q, hq, by rw [ha, hqk], hqB, Or.inr hqk⟩
  -- the records, one after another, each at least `G` beyond the previous one and as high
  have hlist : ∀ (L B : ℕ) (a : ℤ), (k = 0 ∨ a = k) → ∃ ms : List ℕ+, ms.length = L ∧
      (∀ m ∈ ms, IsJumpRecord c m ∧ B ≤ (m : ℕ) ∧ (k = 0 ∨ height c m = k)) ∧
      (∀ m, ms.head? = some m → a ≤ height c m) ∧
      ∀ i, i + 1 < ms.length → (ms.getD i 1 : ℕ) + G ≤ ms.getD (i + 1) 1 ∧
        height c (ms.getD i 1) ≤ height c (ms.getD (i + 1) 1) := by
    intro L
    induction L with
    | zero => exact fun B a _ => ⟨[], rfl, by simp, by simp, fun i hi => by simp at hi⟩
    | succ L ih =>
      intro B a ha
      obtain ⟨q, hq, hqa, hqB, hqk⟩ := hnext B a ha
      obtain ⟨ms, hlen, hall, hhead, hcons⟩ := ih ((q : ℕ) + G) (height c q) hqk
      refine ⟨q :: ms, by simp [hlen], fun m hm => ?_, fun m hm => ?_, fun i hi => ?_⟩
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨hq, hqB, hqk⟩
        · obtain ⟨h1, h2, h3⟩ := hall m hm
          exact ⟨h1, by omega, h3⟩
      · simp only [List.head?_cons, Option.some.injEq] at hm
        rw [← hm]
        exact hqa
      · cases i with
        | zero =>
          obtain ⟨m₀, ms', rfl⟩ : ∃ m₀ ms', ms = m₀ :: ms' := by
            cases ms with
            | nil => simp at hi
            | cons m₀ ms' => exact ⟨m₀, ms', rfl⟩
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          exact ⟨(hall m₀ List.mem_cons_self).2.1, hhead m₀ rfl⟩
        | succ i =>
          simp only [List.getD_cons_succ]
          exact hcons i (by simp only [List.length_cons] at hi; omega)
  obtain ⟨ms, hlen, hall, -, hcons⟩ := hlist L B k (Or.inr rfl)
  exact ⟨ms, hlen, fun m hm => ⟨(hall m hm).1, (hall m hm).2.1⟩, hcons⟩

/-- The entries of an increasing list increase with their index. -/
theorem getD_lt_getD_of_pairwise {l : List ℕ+} (hl : l.Pairwise (· < ·)) {i j : ℕ} (hij : i < j)
    (hj : j < l.length) : l.getD i 1 < l.getD j 1 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
  exact List.pairwise_iff_getElem.mp hl i j (by omega) hj hij

/-- The rest of the third paragraph of the proof of Theorem 20: for `c` without an identity tail,
starts `y_1 < ⋯ < y_k`, `k ≥ 2`, all at least `δ - 2`, and an even `δ`, some list meets the
conditions of the search (`IsGoodRecordList`). Take jump records `m_2 < ⋯ < m_k` whose heights never
decrease (`exists_jumpRecords_spread`), with `D̂_2 = m_2 - y_2 > D_τ` and with every
gap `m_i - m_{i-1}` larger than the largest start `y_k`. The gap `y_i - y_{i-1}` between two starts
is less than `y_k`, so `D̂_i - D̂_{i-1} = (m_i - m_{i-1}) - (y_i - y_{i-1}) > 0`; the debts `δ̂_i`
never decrease, because the heights never decrease and the `y_i` increase; and `δ̂_2 ≥ δ`, since
`A(m_2) ≥ 1` (Lemma 6) and `y_2 > y_1 ≥ δ - 2` give `A(m_2) + y_2 ≥ 1 + (δ - 1) = δ`, and
`δ` is even. -/
theorem exists_goodRecordList (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) {Dτ δ : ℕ}
    (hδ : Even δ) {ys : List ℕ+} (hys : ys.Pairwise (· < ·)) (hk : 2 ≤ ys.length)
    (hge : ∀ y ∈ ys, δ ≤ (y : ℕ) + 2) : ∃ ms, IsGoodRecordList c Dτ δ ys ms := by
  obtain ⟨e, he⟩ := hδ
  -- the largest start `y_k`, and the starts below it
  have hyk : ∀ j, j < ys.length → ys.getD j 1 ≤ ys.getD (ys.length - 1) 1 := by
    intro j hj
    rcases Nat.lt_or_ge j (ys.length - 1) with hlt | hge'
    · exact (getD_lt_getD_of_pairwise hys hlt (by omega)).le
    · rw [show j = ys.length - 1 by omega]
  have hy1 : δ ≤ (ys.getD 0 1 : ℕ) + 2 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hge _ (List.getElem_mem _)
  -- jump records with `D̂_2 > D_τ` and every gap larger than `y_k`, heights not decreasing
  obtain ⟨ms, hlen, hrec, hcons⟩ := exists_jumpRecords_spread c hc (ys.length - 1)
    ((ys.getD (ys.length - 1) 1 : ℕ) + Dτ + 1) ((ys.getD (ys.length - 1) 1 : ℕ) + 1)
  have hmem : ∀ j, j < ms.length → ms.getD j 1 ∈ ms := fun j hj => by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  -- the planned displacements and debts at the records
  have hD : ∀ j, j < ms.length →
      afterYesDisp Dτ ys ms (j + 1) = (ms.getD j 1 : ℕ) - ys.getD (j + 1) 1 := fun j hj => by
    rw [afterYesDisp, ite_eq_left hj]
  have hδ' : ∀ j, j < ms.length →
      afterYesDebt c δ ys ms (j + 1) = recordDebt c (ms.getD j 1) (ys.getD (j + 1) 1) :=
    fun j hj => by rw [afterYesDebt, ite_eq_left hj]
  refine ⟨ms, by omega, fun m hm => (hrec m hm).1, ?_, fun j hj1 hjL => ?_⟩
  · -- `m_2 < ⋯ < m_k`: each record lies beyond the previous one
    refine List.isChain_iff_pairwise.mp (List.isChain_iff_getElem.mpr fun i hi => ?_)
    have h := (hcons i hi).1
    rw [List.getD_eq_getElem ms 1 (show i < ms.length by omega), List.getD_eq_getElem _ _ hi] at h
    exact (PNat.coe_lt_coe _ _).mp (by omega)
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, hD j (by omega), hδ' j (by omega)]
  have hmj := hrec _ (hmem j (by omega))
  have hheight := (jump_records c).1 _ hmj.1
  have hykj := hyk (j + 1) (by omega)
  cases j with
  | zero =>
    -- `D̂_2 = m_2 - y_2 > D_τ` and `δ̂_2 ≥ δ`
    have hy12 := getD_lt_getD_of_pairwise hys (show 0 < 0 + 1 by omega) (by omega)
    rw [← PNat.coe_lt_coe] at hy12
    rw [← PNat.coe_le_coe] at hykj
    refine ⟨by rw [afterYesDisp]; omega, ?_⟩
    rw [afterYesDebt]
    unfold recordDebt
    omega
  | succ i =>
    -- `D̂_{i+1} < D̂_{i+2}`, since the gap between the records is larger than the one between the
    -- starts; and the debts do not decrease
    rw [hD i (by omega), hδ' i (by omega)]
    obtain ⟨hgap, hh⟩ := hcons i (by omega)
    have hmi := hrec _ (hmem i (by omega))
    have hyi := getD_lt_getD_of_pairwise hys (show i + 1 < i + 1 + 1 by omega) (by omega)
    rw [← PNat.coe_lt_coe] at hyi
    rw [← PNat.coe_le_coe] at hykj
    have hy1' := (ys.getD (i + 1) 1).pos
    refine ⟨by omega, ?_⟩
    unfold recordDebt
    omega

/-- The records `m_2 < ⋯ < m_k` that the search finds after a first "Yes" at the time `τ` (the third
paragraph of the proof of Theorem 20), for the starts `y_1 < ⋯ < y_k` of `S_τ` (`firstYesStarts`),
and the displacement `D_τ` and the debt `δ` of the walk before the first "Yes" on `c`, which are
natural numbers (`preYes_displacement_nonneg`, `debt_nonneg_even_monotone`). -/
noncomputable def afterYesRecords (c : Equiv.Perm ℕ+) (τ : ℕ) : List ℕ+ :=
  goodRecordList c (displacement (preYesMove (report c)) τ).toNat
    (debt (preYesMove (report c)) τ).toNat (firstYesStarts c τ)

/-- "Such lists exist, so the search ends" (the third paragraph of the proof of Theorem 20): on `c`
without an identity tail, after a first "Yes" at the time `τ ≥ 1` with `S_τ` of `k ≥ 2` starts, the
search finds records that meet its conditions, since the starts of `S_τ` are at least `δ - 2`
(`consistentStarts_first_yes_ge`) and `δ` is even (`exists_goodRecordList`). -/
theorem afterYesRecords_spec (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) {τ : ℕ} (hτ : 1 ≤ τ)
    (hk : 2 ≤ (firstYesStarts c τ).length) :
    IsGoodRecordList c (displacement (preYesMove (report c)) τ).toNat
      (debt (preYesMove (report c)) τ).toNat (firstYesStarts c τ) (afterYesRecords c τ) := by
  obtain ⟨hsorted, hmem⟩ := firstYesStarts_spec c hτ
  have hge := (consistentStarts_first_yes_ge c (ρ := fun s => decide (s = τ)) hτ
    (fun s _ hs => by simp only [decide_eq_false_iff_not]; omega) (by simp)).1
  obtain ⟨h0, ⟨e, he⟩, -⟩ := (debt_nonneg_even_monotone (preYesMove (report c))).1 τ
  refine goodRecordList_spec c hk (exists_goodRecordList c hc ⟨e.toNat, by omega⟩ hsorted hk
    fun y hy => ?_)
  have := hge y ((hmem y).mp hy)
  omega

/-- When `S_τ` has at most one start, no records are needed, and the search finds none: the list is
`[]`. -/
theorem afterYesRecords_eq_nil (c : Equiv.Perm ℕ+) {τ : ℕ}
    (hk : (firstYesStarts c τ).length < 2) : afterYesRecords c τ = [] := by
  unfold afterYesRecords goodRecordList
  rw [dite_eq_right fun h => absurd h.1 (by omega)]

/-! ## After the first "Yes": the walk -/

/-- The planned displacements of the walk after a first "Yes" at the time `τ` (the fourth paragraph
of the proof of Theorem 20, *The walk*): `D̂_1 := D_τ`, and `D̂_i = m_i - y_i` for the starts
`y_1 < ⋯ < y_k` of `S_τ` (`firstYesStarts`) and the records `m_2 < ⋯ < m_k` that the search finds
(`afterYesRecords`), as `afterYesDisp` arranges them. -/
noncomputable def afterYesPlanDisp (c : Equiv.Perm ℕ+) (τ : ℕ) : ℕ → ℕ :=
  afterYesDisp (displacement (preYesMove (report c)) τ).toNat (firstYesStarts c τ)
    (afterYesRecords c τ)

/-- The planned debts of the walk after a first "Yes" at the time `τ` (the fourth paragraph of the
proof of Theorem 20, *The walk*): `δ̂_1 := δ`, the debt at `τ`, and `δ̂_i = 2⌊(A(m_i) + y_i)/2⌋`
for the starts of `S_τ` and the records that the search finds, as `afterYesDebt` arranges them. -/
noncomputable def afterYesPlanDebt (c : Equiv.Perm ℕ+) (τ : ℕ) : ℕ → ℕ :=
  afterYesDebt c (debt (preYesMove (report c)) τ).toNat (firstYesStarts c τ) (afterYesRecords c τ)

/-- The walk of the proof of Theorem 20 for a first "Yes" at the time `τ`: up to `τ`, the walk
before the first "Yes" (`preYesMove`); after `τ`, the walk of the fourth paragraph, "Once the search
has ended, Bob goes, with `(D̂_1, δ̂_1) := (D_τ, δ)` and for `i = 2, …, k` in turn, from `D̂_{i-1}`
to `D̂_i` as in Definition 8, hovering `(δ̂_i - δ̂_{i-1})/2` times and marching `D̂_i - D̂_{i-1}`
steps": the walk through the plan of the planned displacements and debts (`planMove`). Beyond the
time `T_k`, where no move is planned, it steps right. -/
noncomputable def adaptOnceWalk (c : Equiv.Perm ℕ+) (τ t : ℕ) : ℤˣ :=
  if t ≤ τ then preYesMove (report c) t
  else planMove (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) t

/-- The moves of the strategy of the proof of Theorem 20 along a report history `h`: while `h` has
no "Yes", the walk before the first "Yes"; once it has one, the walk for a first "Yes" at its time
`τ = h.idxOf true + 1` (`adaptOnceWalk`). So before the first "Yes" the moves are fixed in advance,
and after it they depend only on `τ`. -/
noncomputable def adaptOnceMoves (c : Equiv.Perm ℕ+) (h : List Bool) : ℕ → ℤˣ :=
  if true ∈ h then adaptOnceWalk c (h.idxOf true + 1) else preYesMove (report c)

open Classical in
/-- The strategy of Theorem 20, the one that the algorithm of its proof computes (Definition 16's
`σ = R_c`): at a history `h` of length `t`, it guesses the cell `z + D_t` if `S_t = {z}`, with `S_t`
computed from its own displacements along `h` ("He guesses at the first time Lemma 17 finds a
singleton"), and otherwise it makes the move `d_{t+1}` of `adaptOnceMoves`. -/
noncomputable def adaptOnce (c : Equiv.Perm ℕ+) : Strategy := fun h =>
  if hS : ∃ z, consistentStartsOfHistory c (displacement (adaptOnceMoves c h)) h = {z} then
    .guess (((Classical.choose hS : ℕ+) : ℤ) +
      displacement (adaptOnceMoves c h) h.length).toNat.toPNat'
  else .move (adaptOnceMoves c h (h.length + 1))

/-! ## The trolley is isolated -/

/-- The planned debts are even when `δ` is, since `δ̂_i = recordDebt c m_i y_i` is twice a natural
number for `i ≥ 2`. -/
theorem even_afterYesDebt (c : Equiv.Perm ℕ+) {δ : ℕ} (hδ : Even δ) (ys ms : List ℕ+) (j : ℕ) :
    Even (afterYesDebt c δ ys ms j) := by
  induction j with
  | zero => exact hδ
  | succ j ih =>
    rw [afterYesDebt]
    split_ifs
    · exact even_two_mul _
    · exact ih

/-- The planned displacements and debts form a plan (`IsPlan`) when `δ` is even and the records meet
the conditions of the search, or there are none: at the index of a record, `D̂_{i-1} < D̂_i` and
`δ̂_{i-1} ≤ δ̂_i` are conditions of the search, and `δ̂_i - δ̂_{i-1}` is even since both debts are
(`even_afterYesDebt`); beyond the last record the walk marches one step at each index. -/
theorem isPlan_afterYesDisp (c : Equiv.Perm ℕ+) {Dτ δ : ℕ} (hδ : Even δ) {ys ms : List ℕ+}
    (hms : ms = [] ∨ IsGoodRecordList c Dτ δ ys ms) :
    IsPlan (afterYesDisp Dτ ys ms) (afterYesDebt c δ ys ms) := by
  intro y hy
  obtain ⟨j, rfl⟩ : ∃ j, y = j + 1 := ⟨y - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_cases hj : j < ms.length
  · -- the index of a record: the conditions of the search, and both debts are even
    have hgood : IsGoodRecordList c Dτ δ ys ms := hms.resolve_left fun h => by simp [h] at hj
    obtain ⟨hD, hδle⟩ := hgood.2.2.2 (j + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hD hδle
    obtain ⟨a, ha⟩ := even_afterYesDebt c hδ ys ms (j + 1)
    obtain ⟨b, hb⟩ := even_afterYesDebt c hδ ys ms j
    exact ⟨by omega, hδle, ⟨a - b, by omega⟩⟩
  · -- beyond the last record: one step right, and the debt stays
    have hD : afterYesDisp Dτ ys ms (j + 1) = afterYesDisp Dτ ys ms j + 1 := by
      rw [afterYesDisp, ite_eq_right hj]
    have hδ' : afterYesDebt c δ ys ms (j + 1) = afterYesDebt c δ ys ms j := by
      rw [afterYesDebt, ite_eq_right hj]
    rw [hD, hδ', Nat.sub_self]
    exact ⟨le_rfl, le_rfl, ⟨0, rfl⟩⟩

/-- The walk after a first "Yes" at the time `τ ≥ 1`, on `c` without an identity tail, goes through
a plan (`IsPlan`), as the walk along a record chain does by Lemma 9(ii): the debt `δ` is even
(Section 4, `debt_nonneg_even_monotone`), and the records that the search finds meet its conditions
when `S_τ` has `k ≥ 2` starts (`afterYesRecords_spec`) and are none otherwise
(`afterYesRecords_eq_nil`). -/
theorem isPlan_afterYes (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) {τ : ℕ} (hτ : 1 ≤ τ) :
    IsPlan (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) := by
  have hδ : Even (debt (preYesMove (report c)) τ).toNat := by
    obtain ⟨h0, ⟨e, he⟩, -⟩ := (debt_nonneg_even_monotone (preYesMove (report c))).1 τ
    exact ⟨e.toNat, by omega⟩
  unfold afterYesPlanDisp afterYesPlanDebt
  refine isPlan_afterYesDisp c hδ ?_
  by_cases hk : 2 ≤ (firstYesStarts c τ).length
  · exact Or.inr (afterYesRecords_spec c hc hτ hk)
  · exact Or.inl (afterYesRecords_eq_nil c (by omega))

/-- The walk after the first "Yes" starts at the time `τ = D_τ + δ` (the fifth paragraph of the
proof of Theorem 20: "starting from the displacement `D_τ` at the time `τ = D_τ + δ`"): the time of
its plan at the index `0` is `D_τ + δ = τ`, since `D_τ ≥ 0` (`preYes_displacement_nonneg`) and the
debt `δ = τ - D_τ` is not negative (`debt_nonneg_even_monotone`). -/
theorem planTime_afterYes_zero (c : Equiv.Perm ℕ+) (τ : ℕ) :
    planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) 0 = τ := by
  have hD := (preYes_displacement_nonneg (report c) τ).1
  have hδ := ((debt_nonneg_even_monotone (preYesMove (report c))).1 τ).1
  show (displacement (preYesMove (report c)) τ).toNat + (debt (preYesMove (report c)) τ).toNat = τ
  unfold debt at hδ ⊢
  omega

/-- Up to the time `τ`, the walk is the walk before the first "Yes", and so are its
displacements. -/
theorem displacement_adaptOnceWalk_of_le (c : Equiv.Perm ℕ+) {τ t : ℕ} (ht : t ≤ τ) :
    displacement (adaptOnceWalk c τ) t = displacement (preYesMove (report c)) t :=
  displacement_congr fun s _ hst => by rw [adaptOnceWalk, ite_eq_left (hst.trans ht)]

/-- The first step of the fifth paragraph of the proof of Theorem 20, on `c` without an identity
tail, after a first "Yes" at the time `τ ≥ 1`: "As in the proof of Lemma 9(ii)–(iv), starting from
the displacement `D_τ` at the time `τ = D_τ + δ`, the walk is at the displacement `D̂_i` at the time
`T_i := D̂_i + δ̂_i`, for each `i = 2, …, k`, and its displacement never drops below `D_τ ≥ 0`". The
argument of Lemma 9(iv) is its lemma for a plan (`displacement_planMove`), for the plan of the walk
after the first "Yes" (`isPlan_afterYes`), which starts at the time `τ` (`planTime_afterYes_zero`)
from the displacement `D_τ ≥ 0` of the walk before the first "Yes"; before `τ`, that walk never
goes below `0` either (`preYes_displacement_nonneg`). The time `T_i` is the plan's time at the index
`i - 1`. -/
theorem displacement_adaptOnceWalk (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) {τ : ℕ}
    (hτ : 1 ≤ τ) :
    (∀ j, displacement (adaptOnceWalk c τ)
        (planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) j) = afterYesPlanDisp c τ j) ∧
      ∀ t, 0 ≤ displacement (adaptOnceWalk c τ) t := by
  have h0 := planTime_afterYes_zero c τ
  -- after `τ` the walk goes through the plan, from the displacement `D_τ`
  obtain ⟨hend, hge⟩ := displacement_planMove (isPlan_afterYes c hc hτ) (d := adaptOnceWalk c τ)
    fun t ht => by rw [adaptOnceWalk, ite_eq_right (show ¬ t ≤ τ by omega)]
  rw [h0, displacement_adaptOnceWalk_of_le c le_rfl] at hend hge
  have hnn := (preYes_displacement_nonneg (report c) τ).1
  have hpD0 : afterYesPlanDisp c τ 0 = (displacement (preYesMove (report c)) τ).toNat := rfl
  refine ⟨fun j => ?_, fun t => ?_⟩
  · rw [hend j, hpD0]
    omega
  · rcases le_or_gt t τ with ht | ht
    · -- before `τ`, the walk before the first "Yes"
      rw [displacement_adaptOnceWalk_of_le c ht]
      exact (preYes_displacement_nonneg (report c) t).1
    · have := hge t ht.le
      omega

/-- The arithmetic of the fifth paragraph of the proof of Theorem 20 ("Here
`T_i = (m_i - y_i) + 2⌊(A(m_i) + y_i)/2⌋` and `A(m_i) = c(m_i) - m_i`, so `T_i` is `c(m_i)` if
`A(m_i) + y_i` is even and `c(m_i) - 1` if it is odd"), for a jump record `m` and a start `y < m`.
The subtraction `m - y` is exact since `y < m`, and the `toNat` of `A(m) + y` since `A(m) ≥ 1`
(Lemma 6). -/
theorem afterYes_time (c : Equiv.Perm ℕ+) {m y : ℕ+} (hm : IsJumpRecord c m) (hy : y < m) :
    (Even (height c m + (y : ℤ)) → (m : ℕ) - y + recordDebt c m y = (c m : ℕ)) ∧
    (Odd (height c m + (y : ℤ)) → (m : ℕ) - y + recordDebt c m y = (c m : ℕ) - 1) := by
  have h1 := (jump_records c).1 m hm
  have hym := (PNat.coe_lt_coe _ _).mpr hy
  have ha : height c m = ((c m : ℕ) : ℤ) - ((m : ℕ) : ℤ) := rfl
  unfold recordDebt
  constructor
  · -- `A(m) + y` even: `δ̂ = A(m) + y`, and `T = m + A(m) = c(m)`
    rintro ⟨r, hr⟩
    omega
  · -- `A(m) + y` odd: `δ̂ = A(m) + y - 1`, and `T = c(m) - 1`
    rintro ⟨r, hr⟩
    omega

/-- The step "Since `c(m_i) - 1 ≤ T_i ≤ c(m_i)` and `m_i = y_i + D̂_i > y_i`, Lemma 7 applies at
`T_i`, so the start `y_i` reports "No" and every start `z < y_i` reports "Yes"" of the proof of
Theorem 20 (its fifth paragraph), on `c` without an identity tail, after a first "Yes" at the time
`τ ≥ 1`, for `i = 2, …, k`, at the index `j = i - 1` of the plan. The records that the search finds
meet its conditions (`afterYesRecords_spec`): `m_i` is a jump record, and `D̂_i > D̂_{i-1} ≥ 0`, so
`m_i > y_i`. At `T_i` the displacement is `D̂_i = m_i - y_i` (`displacement_adaptOnceWalk`), and
`T_i` is `c(m_i)` or `c(m_i) - 1` (`afterYes_time`); so Lemma 7 applies, with `m = m_i`
(`reading_a_jump_record`). -/
theorem afterYes_observation (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) {τ : ℕ} (hτ : 1 ≤ τ)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j < (firstYesStarts c τ).length) :
    report c ((firstYesStarts c τ).getD j 1 + displacement (adaptOnceWalk c τ)
        (planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) j))
      (planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) j) = false ∧
    ∀ z : ℕ+, z < (firstYesStarts c τ).getD j 1 →
      report c (z + displacement (adaptOnceWalk c τ)
          (planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) j))
        (planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) j) = true := by
  obtain ⟨hlen, hrec, -, hgood⟩ := afterYesRecords_spec c hc hτ (by omega)
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hjm : j < (afterYesRecords c τ).length := by omega
  -- the record `m_i` and the start `y_i`
  have hm : IsJumpRecord c ((afterYesRecords c τ).getD j 1) := by
    rw [List.getD_eq_getElem _ _ hjm]
    exact hrec _ (List.getElem_mem _)
  have hpD : afterYesPlanDisp c τ (j + 1) =
      ((afterYesRecords c τ).getD j 1 : ℕ) - (firstYesStarts c τ).getD (j + 1) 1 := by
    unfold afterYesPlanDisp
    rw [afterYesDisp, ite_eq_left hjm]
  have hpδ : afterYesPlanDebt c τ (j + 1) =
      recordDebt c ((afterYesRecords c τ).getD j 1) ((firstYesStarts c τ).getD (j + 1) 1) := by
    unfold afterYesPlanDebt
    rw [afterYesDebt, ite_eq_left hjm]
  -- `D̂_i > D̂_{i-1} ≥ 0`, so `m_i > y_i`
  have hlt : afterYesPlanDisp c τ j < afterYesPlanDisp c τ (j + 1) := by
    have := (hgood (j + 1) (by omega) (by omega)).1
    rwa [Nat.add_sub_cancel] at this
  have hy : (firstYesStarts c τ).getD (j + 1) 1 < (afterYesRecords c τ).getD j 1 := by
    rw [← PNat.coe_lt_coe]
    omega
  have hy' := (PNat.coe_lt_coe _ _).mpr hy
  -- at `T_i` the displacement is `D̂_i = m_i - y_i`, and `T_i` is `c(m_i)` or `c(m_i) - 1`
  have hD := (displacement_adaptOnceWalk c hc hτ).1 (j + 1)
  rw [hpD] at hD
  have hT : (c ((afterYesRecords c τ).getD j 1) : ℕ) - 1 ≤
        planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) (j + 1) ∧
      planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) (j + 1) ≤
        (c ((afterYesRecords c τ).getD j 1) : ℕ) := by
    obtain ⟨he, ho⟩ := afterYes_time c hm hy
    unfold planTime
    rw [hpD, hpδ]
    rcases Int.even_or_odd (height c ((afterYesRecords c τ).getD j 1) +
      (((firstYesStarts c τ).getD (j + 1) 1 : ℕ+) : ℤ)) with h | h
    · rw [he h]
      omega
    · rw [ho h]
      omega
  -- so Lemma 7 applies, with `m = m_i`
  exact reading_a_jump_record c _ hm _ hy _ hT (displacement (adaptOnceWalk c τ))
    (by rw [hD]; omega)

/-- The consistent-start set `S_t` against the start `x` of the walk for a first "Yes" at the time
`τ` (Definition 3): the starts that, under the walk's displacements, would have stayed on the track
and reproduced every report of `x` through the time `t`. For the time `τ` of the first "Yes" of `x`,
while the play of `adaptOnce c` against `x` is running, this is the play's `S_t`
(`adaptOnce_winsOn_of_singleton`), and the set that the strategy computes from the play's history
(`adaptOnce_consistentStarts`). -/
def adaptOnceStarts (c : Equiv.Perm ℕ+) (τ : ℕ) (x : ℕ+) (t : ℕ) : Set ℕ+ :=
  consistentStarts c (displacement (adaptOnceWalk c τ))
    (fun s => report c (x + displacement (adaptOnceWalk c τ) s) s) t

/-- Up to the time `τ` of its first "Yes", the start `x` reports, under the walk for that first
"Yes", "No" before `τ` and "Yes" at `τ` (`firstYesTime_spec`): the reports of a first "Yes" at `τ`,
since up to `τ` the walk is the walk before the first "Yes". -/
theorem report_adaptOnceWalk_of_le (c : Equiv.Perm ℕ+) (x : ℕ+) {s : ℕ} (hs : 1 ≤ s)
    (hsτ : s ≤ firstYesTime c x) :
    report c (x + displacement (adaptOnceWalk c (firstYesTime c x)) s) s =
      decide (s = firstYesTime c x) := by
  obtain ⟨-, hyes, hno⟩ := firstYesTime_spec c x
  rw [displacement_adaptOnceWalk_of_le c hsτ]
  rcases Nat.lt_or_ge s (firstYesTime c x) with hlt | hge
  · rw [hno s hs hlt, decide_eq_false (show ¬ s = firstYesTime c x by omega)]
  · obtain rfl : s = firstYesTime c x := by omega
    rw [hyes, decide_eq_true rfl]

/-- At the time `τ` of the first "Yes" of `x`, the walk's `S_τ` is the `S_τ` of the walk before the
first "Yes" with the reports of a first "Yes" at `τ`: its starts are those that `firstYesStarts`
lists, `y_1 < ⋯ < y_k`. -/
theorem mem_firstYesStarts_iff (c : Equiv.Perm ℕ+) (x z : ℕ+) :
    z ∈ firstYesStarts c (firstYesTime c x) ↔
      z ∈ adaptOnceStarts c (firstYesTime c x) x (firstYesTime c x) := by
  have hS : adaptOnceStarts c (firstYesTime c x) x (firstYesTime c x) =
      consistentStarts c (displacement (preYesMove (report c)))
        (fun s => decide (s = firstYesTime c x)) (firstYesTime c x) :=
    consistentStarts_congr fun s hs hst =>
      ⟨displacement_adaptOnceWalk_of_le c hst, report_adaptOnceWalk_of_le c x hs hst⟩
  rw [hS]
  exact (firstYesStarts_spec c (firstYesTime_spec c x).1).2 z

/-- Non-emptiness (Section 4) for the walk after a first "Yes" at the time `τ ≥ 1`, on `c` without
an identity tail: `x ∈ S_t` at every time, since `x` reproduces its own reports and stays on the
track, the walk keeping the displacement non-negative (`displacement_adaptOnceWalk`). -/
theorem self_mem_adaptOnceStarts (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) {τ : ℕ}
    (hτ : 1 ≤ τ) (x : ℕ+) (t : ℕ) : x ∈ adaptOnceStarts c τ x t := by
  intro s _ _
  refine ⟨?_, rfl⟩
  have := (displacement_adaptOnceWalk c hc hτ).2 s
  have := x.pos
  omega

/-- In an increasing list, a smaller entry has a smaller index. -/
theorem index_lt_of_getElem_lt {l : List ℕ+} (hl : l.Pairwise (· < ·)) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : l[i] < l[j]) : i < j := by
  by_contra hle
  push Not at hle
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · subst heq
    exact lt_irrefl _ h
  · exact lt_asymm h (List.pairwise_iff_getElem.mp hl j i hj hi hlt)

/-- The rest of the fifth paragraph of the proof of Theorem 20 ("Now let `z ∈ S_τ` be a rival of
`x^*`. … by the time `T_k` only `x^*` is left"), on `c` without an identity tail, for the time `τ`
of the first "Yes" of `x`, with `S_τ = {y_1 < ⋯ < y_k}` (`mem_firstYesStarts_iff`). Let `z ∈ S_τ`
be a rival of `x`. If `z > x`, then `z = y_i` for some `i ≥ 2`, and at `T_i` the trolley, started
at the smaller `x`, reports "Yes" while `z` would report "No" (`afterYes_observation`). If `z < x`,
then `x = y_i` for some `i ≥ 2`, and at `T_i` the trolley reports "No" while `z` would report
"Yes". Either way `z` leaves at `T_i`. The times after `τ` increase (`planTime_strictMono`, a step
that the text does not write), so `T_i ≤ T_k`, and no start re-enters `S`
(`consistentStarts_antitone`): from the time `T_k` on, `S_t = {x}`. -/
theorem afterYes_rivals_eliminated (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) (x : ℕ+)
    {t : ℕ}
    (ht : planTime (afterYesPlanDisp c (firstYesTime c x)) (afterYesPlanDebt c (firstYesTime c x))
      ((firstYesStarts c (firstYesTime c x)).length - 1) ≤ t) :
    adaptOnceStarts c (firstYesTime c x) x t = {x} := by
  have hmem := mem_firstYesStarts_iff c x
  have h1 := (firstYesTime_spec c x).1
  generalize firstYesTime c x = τ at ht hmem h1 ⊢
  have hmono := (planTime_strictMono (isPlan_afterYes c hc h1)).monotone
  have h0 := planTime_afterYes_zero c τ
  have hsorted := (firstYesStarts_spec c h1).1
  -- `x ∈ S_τ`, and `S_t ⊆ S_τ`, since `t ≥ T_k ≥ T_1 = τ`
  have hxτ : x ∈ firstYesStarts c τ := (hmem x).mpr (self_mem_adaptOnceStarts c hc h1 x τ)
  have hτt : τ ≤ t := by
    have := hmono (Nat.zero_le ((firstYesStarts c τ).length - 1))
    omega
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨self_mem_adaptOnceStarts c hc h1 x t, fun z hz => ?_⟩
  have hzτ : z ∈ firstYesStarts c τ := (hmem z).mpr (consistentStarts_antitone c _ _ hτt hz)
  -- a start still in `S_t` reported at every `T_i`, `i = 2, …, k`, what the trolley reported
  have hsame : ∀ j, 1 ≤ j → j < (firstYesStarts c τ).length →
      report c (z + displacement (adaptOnceWalk c τ)
          (planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) j))
        (planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) j) =
      report c (x + displacement (adaptOnceWalk c τ)
          (planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) j))
        (planTime (afterYesPlanDisp c τ) (afterYesPlanDebt c τ) j) := fun j hj1 hj =>
    (hz _ (by have := hmono (Nat.zero_le j); omega)
      ((hmono (show j ≤ (firstYesStarts c τ).length - 1 by omega)).trans ht)).2
  -- the indices of `z` and `x` among `y_1 < ⋯ < y_k`
  obtain ⟨iz, hiz, hze⟩ := List.getElem_of_mem hzτ
  obtain ⟨ix, hix, hxe⟩ := List.getElem_of_mem hxτ
  by_contra hzx
  rcases lt_or_gt_of_ne hzx with hlt | hgt
  · -- `z < x`: `x = y_i` for some `i ≥ 2`; at `T_i` the trolley reports "No" while `z` would
    -- report "Yes"
    have hi := index_lt_of_getElem_lt hsorted hiz hix (by rw [hze, hxe]; exact hlt)
    obtain ⟨hno, hyes⟩ := afterYes_observation c hc h1 (j := ix) (by omega) hix
    rw [List.getD_eq_getElem _ _ hix, hxe] at hno hyes
    have h := hsame ix (by omega) hix
    rw [hno, hyes z hlt] at h
    exact absurd h (by decide)
  · -- `z > x`: `z = y_i` for some `i ≥ 2`; at `T_i` the trolley, started at the smaller `x`,
    -- reports "Yes" while `z` would report "No"
    have hi := index_lt_of_getElem_lt hsorted hix hiz (by rw [hxe, hze]; exact hgt)
    obtain ⟨hno, hyes⟩ := afterYes_observation c hc h1 (j := iz) (by omega) hiz
    rw [List.getD_eq_getElem _ _ hiz, hze] at hno hyes
    have h := hsame iz (by omega) hiz
    rw [hno, hyes x hgt] at h
    exact absurd h (by decide)

/-! ## The play and the win -/

/-- On the history `h` of the reports of `x` up to the time `t`, under the walk for its first "Yes"
at the time `τ = firstYesTime c x`, the strategy's moves are the walk's, through the time `t + 1`:
before `τ` the history has no "Yes", and from `τ` on its first "Yes" is the report at `τ`
(`report_adaptOnceWalk_of_le`), at the index `τ - 1`. -/
theorem adaptOnceMoves_eq (c : Equiv.Perm ℕ+) (x : ℕ+) {t : ℕ} {h : List Bool}
    (hlen : h.length = t)
    (hh : ∀ s, 1 ≤ s → s ≤ t →
      h.getD (s - 1) false = report c (x + displacement (adaptOnceWalk c (firstYesTime c x)) s) s)
    {s : ℕ} (hs : s ≤ t + 1) : adaptOnceMoves c h s = adaptOnceWalk c (firstYesTime c x) s := by
  have h1 := (firstYesTime_spec c x).1
  have hrep : ∀ s, 1 ≤ s → s ≤ firstYesTime c x →
      report c (x + displacement (adaptOnceWalk c (firstYesTime c x)) s) s =
        decide (s = firstYesTime c x) := fun s hs hsτ => report_adaptOnceWalk_of_le c x hs hsτ
  generalize firstYesTime c x = τ at hh h1 hrep ⊢
  -- the entry `i` of the history is the report at the time `i + 1`
  have hentry : ∀ i (hi : i < h.length), i + 1 ≤ τ → h[i] = decide (i + 1 = τ) := by
    intro i hi hiτ
    have := hh (i + 1) (by omega) (by omega)
    rwa [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, hrep (i + 1) (by omega) hiτ] at this
  unfold adaptOnceMoves
  rcases Nat.lt_or_ge t τ with htτ | hτt
  · -- before `τ`: every report so far is "No"
    have hno : true ∉ h := by
      intro hmem
      obtain ⟨i, hi, hhi⟩ := List.getElem_of_mem hmem
      have := hentry i hi (by omega)
      rw [hhi] at this
      have := of_decide_eq_true this.symm
      omega
    rw [ite_eq_right hno, adaptOnceWalk, ite_eq_left (show s ≤ τ by omega)]
  · -- from `τ` on: the first "Yes" is the report at `τ`, at the index `τ - 1`
    have hyes : h[τ - 1]'(by omega) = true := by
      rw [hentry (τ - 1) (by omega) (by omega)]
      exact decide_eq_true (by omega)
    have hidx : h.idxOf true = τ - 1 := by
      rw [List.idxOf, List.findIdx_eq (by omega)]
      refine ⟨by simp [hyes], fun j hj => ?_⟩
      have hne : ¬ j + 1 = τ := by omega
      simp [hentry j (by omega) (by omega), hne]
    rw [ite_eq_left (List.mem_iff_getElem.mpr ⟨τ - 1, by omega, hyes⟩), hidx,
      Nat.sub_add_cancel h1]

/-- `S_t` is Bob's information, for the strategy of Theorem 20: on the history `h` of the reports of
`x` up to the time `t` under the walk for its first "Yes", the set that the strategy computes from
`h`, with its own displacements along `h`, is the walk's `S_t` (`adaptOnceStarts`), since its moves
are the walk's (`adaptOnceMoves_eq`). -/
theorem adaptOnce_consistentStarts (c : Equiv.Perm ℕ+) (x : ℕ+) {t : ℕ} {h : List Bool}
    (hlen : h.length = t)
    (hh : ∀ s, 1 ≤ s → s ≤ t →
      h.getD (s - 1) false = report c (x + displacement (adaptOnceWalk c (firstYesTime c x)) s) s) :
    consistentStartsOfHistory c (displacement (adaptOnceMoves c h)) h =
      adaptOnceStarts c (firstYesTime c x) x t := by
  unfold consistentStartsOfHistory adaptOnceStarts
  rw [hlen]
  exact consistentStarts_congr fun s hs hst =>
    ⟨displacement_congr fun k _ hk => adaptOnceMoves_eq c x hlen hh (by omega), hh s hs hst⟩

/-- The end of the proof of Theorem 20, on `c` without an identity tail: if the walk's `S_t` is a
singleton at some time `t` after the first "Yes" of `x`, at the time `τ`, then the strategy wins on
`x`. The walk's displacement never becomes negative (`displacement_adaptOnceWalk`), so the trolley
never reaches the cliff and the play goes on until Bob guesses; at the first time `S_t` is a
singleton he guesses ("He guesses at the first time Lemma 17 finds a singleton"), and he is right
since the trolley's start stays in `S_t`, by the win condition of Section 4
(`consistentStarts_singleton_retrieves`; a step that the text does not write, which the proof of
Theorem 10 writes). Up to that time the play is running with the walk's displacements, and the set
that the strategy computes is the play's `S_t` (`adaptOnce_consistentStarts`); Bob does not guess
earlier: before the first "Yes", `S_t` is infinite (`not_singleton_of_no_yes`, a step that the text
does not write), and after it, `S_t` is not yet a singleton. -/
theorem adaptOnce_winsOn_of_singleton (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) (x : ℕ+)
    (hS : ∃ t, firstYesTime c x ≤ t ∧ ∃ z, adaptOnceStarts c (firstYesTime c x) x t = {z}) :
    WinsOn c (adaptOnce c) x := by
  classical
  have h1 := (firstYesTime_spec c x).1
  -- the first time `T ≥ τ` at which `S_T` is a singleton, `S_T = {z}`
  obtain ⟨-, z, hz⟩ := Nat.find_spec hS
  -- until then the play goes on: the trolley never reaches the cliff, and Bob does not guess
  have hrun : ∀ t ≤ Nat.find hS, ∃ h, play c (adaptOnce c) x t =
      .running (displacement (adaptOnceWalk c (firstYesTime c x)) t) h ∧
      ∀ s ≤ t, displacement (playMove c (adaptOnce c) x) s =
        displacement (adaptOnceWalk c (firstYesTime c x)) s := by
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
      -- the history records the reports of `x` under the walk
      have hh : ∀ s, 1 ≤ s → s ≤ t → h.getD (s - 1) false =
          report c (x + displacement (adaptOnceWalk c (firstYesTime c x)) s) s :=
        fun s hs hst => by rw [play_running_getD hplay hs hst, hdisp s hst]
      -- the set that the strategy computes from `h` is the walk's `S_t`, not a singleton: Bob moves
      have hnot :
          ¬ ∃ w, consistentStartsOfHistory c (displacement (adaptOnceMoves c h)) h = {w} := by
        rw [adaptOnce_consistentStarts c x hlen hh]
        rcases Nat.lt_or_ge t (firstYesTime c x) with htτ | hτt
        · -- before the first "Yes", `S_t` is infinite
          exact not_singleton_of_no_yes c _
            (fun s => report c (x + displacement (adaptOnceWalk c (firstYesTime c x)) s) s) t
            fun s hs hst => (report_adaptOnceWalk_of_le c x hs (by omega)).trans
              (decide_eq_false (by omega))
        · -- after it, `S_t` is not yet a singleton
          exact fun hw => Nat.find_min hS (show t < Nat.find hS by omega) ⟨hτt, hw⟩
      have hmove : adaptOnce c h = .move (adaptOnceWalk c (firstYesTime c x) (t + 1)) := by
        dsimp only [adaptOnce]
        rw [dite_eq_right hnot, hlen, adaptOnceMoves_eq c x hlen hh le_rfl]
      -- the walk keeps the displacement non-negative: the trolley does not reach the cliff
      have hne : (x : ℤ) + (displacement (adaptOnceWalk c (firstYesTime c x)) t +
          adaptOnceWalk c (firstYesTime c x) (t + 1)) ≠ 0 := by
        have h0 := (displacement_adaptOnceWalk c hc h1).2 (t + 1)
        rw [displacement_succ] at h0
        have := x.pos
        omega
      have hplay' : play c (adaptOnce c) x (t + 1) =
          .running (displacement (adaptOnceWalk c (firstYesTime c x)) (t + 1))
            (h ++ [report c (x + displacement (adaptOnceWalk c (firstYesTime c x)) (t + 1))
              (t + 1)]) := by
        rw [play_succ, hplay, displacement_succ]
        simp only [step, hmove, hne, ↓reduceIte, hlen]
      refine ⟨_, hplay', fun s hs => ?_⟩
      rcases Nat.lt_or_ge s (t + 1) with hlt | hge
      · exact hdisp s (by omega)
      · obtain rfl : s = t + 1 := by omega
        exact displacement_playMove hplay'
  -- at the time `T` the play is running, its `S_T` is `{z}`, and Bob guesses the cell `z + D_T`
  obtain ⟨h, hplay, hdisp⟩ := hrun _ le_rfl
  have hlen := play_running_length hplay
  have hh : ∀ s, 1 ≤ s → s ≤ Nat.find hS → h.getD (s - 1) false =
      report c (x + displacement (adaptOnceWalk c (firstYesTime c x)) s) s :=
    fun s hs hst => by rw [play_running_getD hplay hs hst, hdisp s hst]
  have hcomp := adaptOnce_consistentStarts c x hlen hh
  have hplayS : consistentStarts c (displacement (playMove c (adaptOnce c) x))
      (fun s => report c (x + displacement (playMove c (adaptOnce c) x) s) s) (Nat.find hS) =
      adaptOnceStarts c (firstYesTime c x) x (Nat.find hS) :=
    consistentStarts_congr fun s _ hst => ⟨hdisp s hst, by simp only [hdisp s hst]⟩
  have hS' : ∃ w, consistentStartsOfHistory c (displacement (adaptOnceMoves c h)) h = {w} :=
    ⟨z, hcomp.trans hz⟩
  have hchoose : Classical.choose hS' = z :=
    Set.singleton_eq_singleton_iff.mp ((Classical.choose_spec hS').symm.trans (hcomp.trans hz))
  have hDT : displacement (adaptOnceMoves c h) (Nat.find hS) =
      displacement (playMove c (adaptOnce c) x) (Nat.find hS) := by
    rw [hdisp _ le_rfl]
    exact displacement_congr fun k _ hk => adaptOnceMoves_eq c x hlen hh (by omega)
  have hguess : adaptOnce c h = .guess (((z : ℤ) +
      displacement (playMove c (adaptOnce c) x) (Nat.find hS)).toNat.toPNat') := by
    dsimp only [adaptOnce]
    rw [dite_eq_left hS', hchoose, hlen, hDT]
  -- he is right, by the win condition: the guessed cell is the trolley's
  obtain ⟨-, hpos, hwin⟩ := consistentStarts_singleton_retrieves c (adaptOnce c) x _ hplay z
    (hplayS.trans hz)
  refine ⟨_, hwin _ ?_ hguess⟩
  have h0 : 0 < ((z : ℤ) + displacement (playMove c (adaptOnce c) x) (Nat.find hS)).toNat := by
    omega
  rw [PNat.toPNat'_coe h0]
  omega

/-- The strategy of Theorem 20 wins on every start, on `c` without an identity tail: by the time
`T_k ≥ τ` only `x` is left (`afterYes_rivals_eliminated`), so the walk's `S_t` is a singleton at a
time after the first "Yes", and Bob guesses right (`adaptOnce_winsOn_of_singleton`). -/
theorem adaptOnce_wins (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) (x : ℕ+) :
    WinsOn c (adaptOnce c) x := by
  have hT := (planTime_strictMono (isPlan_afterYes c hc (firstYesTime_spec c x).1)).monotone
    (Nat.zero_le ((firstYesStarts c (firstYesTime c x)).length - 1))
  rw [planTime_afterYes_zero] at hT
  exact adaptOnce_winsOn_of_singleton c hc x ⟨_, hT, x, afterYes_rivals_eliminated c hc x le_rfl⟩

/-! ## The algorithm -/

/-- The reports read from a list `ℓ` of labels (`reportAt`), with "No" at a cell beyond the list, a
placeholder on which no compared statement relies: the algorithm asks for the labels of every cell
that the walk before the first "Yes" reads (`preYesMove_labels`). -/
def labelReports (ℓ : List ℕ+) (k : ℤ) (s : ℕ) : Bool :=
  (reportAt ℓ k s).getD false

/-- Read from the labels of the first `N ≥ 3t` cells, the reports at the positions `k ≤ 3t` are
`c`'s (`reportAt_labels`). -/
theorem labelReports_labels (c : Equiv.Perm ℕ+) {N t : ℕ} (hN : 3 * t ≤ N) {k : ℤ}
    (hk : k ≤ 3 * (t : ℤ)) (s : ℕ) : labelReports (labels c N) k s = report c k s := by
  rw [labelReports, reportAt_labels, ite_eq_left (show k ≤ (N : ℤ) by omega)]
  rfl

/-- The first paragraph of the proof of Theorem 20, "Whether a start `z` reports "Yes" at the time
`t` depends only on `c(z+D_t)`, so it is computed from the labels": read from the labels of the
first `N ≥ 3t` cells, the displacements of the walk before the first "Yes" up to the time `t` are
those of the walk on `c`, since up to `t` it reads the positions `k ≤ 3t` only
(`preYesDisps_congr`). -/
theorem preYesDisps_labels (c : Equiv.Perm ℕ+) {N t : ℕ} (hN : 3 * t ≤ N) :
    preYesDisps (labelReports (labels c N)) t = preYesDisps (report c) t :=
  preYesDisps_congr fun _ hk s => labelReports_labels c hN hk s

/-- The sixth paragraph of the proof of Theorem 20, "Before the first "Yes" the moves are computed
as in the first paragraph": read from the labels of the first `N ≥ 3t` cells, the moves of the walk
before the first "Yes" up to the time `t` are those of the walk on `c`, since its displacements are
(`preYesDisps_labels`). -/
theorem preYesMove_labels (c : Equiv.Perm ℕ+) {N t : ℕ} (hN : 3 * t ≤ N) {s : ℕ} (hs : s ≤ t) :
    preYesMove (labelReports (labels c N)) s = preYesMove (report c) s := by
  have hD : ∀ r ≤ t, displacement (preYesMove (labelReports (labels c N))) r =
      displacement (preYesMove (report c)) r := fun r hr => by
    rw [← dispOfList_preYesDisps _ hr, ← dispOfList_preYesDisps _ hr, preYesDisps_labels c hN]
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · simp [preYesMove]
  · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h1 := displacement_succ (preYesMove (labelReports (labels c N))) s
    have h2 := displacement_succ (preYesMove (report c)) s
    rw [hD (s + 1) hs, hD s (by omega)] at h1
    exact Units.ext (by omega)

/-- Lemma 17's input for `S_τ` after a first "Yes" at the time `τ`: the pairs `(D_s, ρ_s)`,
`s = 1, …, τ`, of the walk before the first "Yes", given by its list `Ds` of displacements, and of
the reports of a first "Yes" at `τ`, "No" before `τ` and "Yes" at `τ`. -/
def firstYesInput (Ds : List ℤ) (τ : ℕ) : List (ℤ × Bool) :=
  (List.range τ).map fun r => (dispOfList Ds (r + 1), decide (r + 1 = τ))

/-- Lemma 17's `S_t` on `firstYesInput` is the `S_τ` whose starts `firstYesStarts` lists. -/
theorem consistentStartsOfHistory_firstYesInput (c : Equiv.Perm ℕ+) (τ : ℕ) :
    consistentStartsOfHistory c
        (fun s => (firstYesInput (preYesDisps (report c) τ) τ).unzip.1.getD (s - 1) 0)
        (firstYesInput (preYesDisps (report c) τ) τ).unzip.2 =
      consistentStarts c (displacement (preYesMove (report c))) (fun s => decide (s = τ)) τ := by
  rw [consistentStartsOfHistory_unzip]
  have hlen : (firstYesInput (preYesDisps (report c) τ) τ).length = τ := by simp [firstYesInput]
  rw [hlen]
  refine consistentStarts_congr fun s hs hst => ?_
  have hentry : inputAt (firstYesInput (preYesDisps (report c) τ) τ) s =
      (dispOfList (preYesDisps (report c) τ) s, decide (s = τ)) := by
    rw [inputAt_of_le hs (by rw [hlen]; exact hst)]
    simp only [firstYesInput, List.getElem_map, List.getElem_range, Nat.sub_add_cancel hs]
  rw [hentry, dispOfList_preYesDisps _ hst]
  exact ⟨rfl, rfl⟩

/-- "Lemma 17 computes it as `S_τ = {y_1 < ⋯ < y_k}`" (the second paragraph of the proof of
Theorem 20): an algorithm `G` with the property of Lemma 17's statement, given the pairs
`(D_s, ρ_s)` of the walk before the first "Yes" up to the time `τ ≥ 1` and of the reports of a
first "Yes" at `τ`, answers the starts of `S_τ` in increasing order, `firstYesStarts c τ`. `S_τ` is
finite by clock finiteness (`consistentStarts_first_yes_ge`), so the answer lists its elements in
increasing order, and two increasing lists with the same elements are equal. -/
theorem answer_firstYesInput {G : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))}
    (hG : IsGuessAlgorithm G) (c : Equiv.Perm ℕ+) {τ : ℕ} (hτ : 1 ≤ τ) :
    answer G c (firstYesInput (preYesDisps (report c) τ) τ) = some (some (firstYesStarts c τ)) := by
  obtain ⟨v, hv, hnone, hl, -⟩ := hG c (firstYesInput (preYesDisps (report c) τ) τ)
  rw [consistentStartsOfHistory_firstYesInput] at hnone hl
  have hfin := (consistentStarts_first_yes_ge c (ρ := fun s => decide (s = τ)) hτ
    (fun s _ hs => by simp only [decide_eq_false_iff_not]; omega) (by simp)).2
  obtain ⟨l, rfl⟩ := Option.ne_none_iff_exists'.mp fun h => (hnone.mp h) hfin
  obtain ⟨hsorted, hmem⟩ := hl l rfl
  obtain ⟨hsorted', hmem'⟩ := firstYesStarts_spec c hτ
  rw [hv, List.Pairwise.eq_of_mem_iff hsorted hsorted' fun z => (hmem z).trans (hmem' z).symm]

/-- `δ̂ = 2⌊(A(m) + y)/2⌋` read from a list `ℓ` of labels that holds the cells `1, …, m`, with the
height read as a natural number (`heightAt`), which is exact for a jump record. -/
def recordDebtAt (ℓ : List ℕ+) (m y : ℕ+) : ℕ :=
  2 * ((heightAt ℓ m + y) / 2)

/-- The planned debts of the walk after the first "Yes" (`afterYesDebt`), with each `δ̂_i` read from
a list `ℓ` of labels (`recordDebtAt`). -/
def afterYesDebtAt (ℓ : List ℕ+) (δ : ℕ) (ys ms : List ℕ+) : ℕ → ℕ
  | 0 => δ
  | j + 1 => if j < ms.length then recordDebtAt ℓ (ms.getD j 1) (ys.getD (j + 1) 1)
      else afterYesDebtAt ℓ δ ys ms j

/-- Read from the labels of the first `N` cells, the planned debts for jump records among these
cells are `afterYesDebt`'s (`heightAt_labels`; a jump record has positive height, Lemma 6). -/
theorem afterYesDebtAt_labels (c : Equiv.Perm ℕ+) {N δ : ℕ} {ys ms : List ℕ+}
    (hms : ∀ m ∈ ms, IsJumpRecord c m ∧ (m : ℕ) ≤ N) (j : ℕ) :
    afterYesDebtAt (labels c N) δ ys ms j = afterYesDebt c δ ys ms j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [afterYesDebtAt, afterYesDebt]
    split_ifs with hj
    · have hm := hms (ms.getD j 1) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _)
      have hpos := (jump_records c).1 _ hm.1
      unfold recordDebtAt recordDebt
      rw [heightAt_labels c (ms.getD j 1).pos hm.2, PNat.coe_toPNat']
      omega
    · exact ih

/-- The conditions of the search (`IsGoodRecordList`), checked from a list `ℓ` of labels that holds
the cells of `ms`: as many records as starts but one, each a jump record (`isJumpRecordAt`), each
beyond the previous one, and the inequalities between the planned displacements and debts, the debts
read from `ℓ` (`afterYesDebtAt`). -/
def isGoodRecordListAt (ℓ : List ℕ+) (Dτ δ : ℕ) (ys ms : List ℕ+) : Bool :=
  decide (ms.length + 1 = ys.length) &&
    (ms.all (fun m => isJumpRecordAt ℓ m) &&
      ((List.range (ms.length - 1)).all (fun i => decide (ms.getD i 1 < ms.getD (i + 1) 1)) &&
        (List.range' 1 ms.length).all fun j =>
          decide (afterYesDisp Dτ ys ms (j - 1) < afterYesDisp Dτ ys ms j ∧
            afterYesDebtAt ℓ δ ys ms (j - 1) ≤ afterYesDebtAt ℓ δ ys ms j)))

/-- Read from the labels of the first `N` cells, the check of a list of cells among them is the
conditions of the search: the jump records by `isJumpRecordAt_labels`, the order through
consecutive records (`List.isChain_iff_pairwise`), and the debts by `afterYesDebtAt_labels`, once
the records are jump records. -/
theorem isGoodRecordListAt_labels (c : Equiv.Perm ℕ+) {N Dτ δ : ℕ} {ys ms : List ℕ+}
    (hN : ∀ m ∈ ms, (m : ℕ) ≤ N) :
    isGoodRecordListAt (labels c N) Dτ δ ys ms = true ↔ IsGoodRecordList c Dτ δ ys ms := by
  -- the jump records, read from the labels
  have hjump : (∀ m ∈ ms, isJumpRecordAt (labels c N) m = true) ↔ ∀ m ∈ ms, IsJumpRecord c m :=
    forall₂_congr fun m hm => by rw [isJumpRecordAt_labels c m.pos (hN m hm), PNat.coe_toPNat']
  -- the order, through consecutive records
  have horder : (∀ i ∈ List.range (ms.length - 1),
      decide (ms.getD i 1 < ms.getD (i + 1) 1) = true) ↔ ms.Pairwise (· < ·) := by
    rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
    constructor
    · intro h i hi
      have := h i (List.mem_range.mpr (by omega))
      rwa [decide_eq_true_iff, List.getD_eq_getElem _ _ (show i < ms.length by omega),
        List.getD_eq_getElem _ _ hi] at this
    · intro h i hi
      rw [List.mem_range] at hi
      rw [decide_eq_true_iff, List.getD_eq_getElem _ _ (show i < ms.length by omega),
        List.getD_eq_getElem _ _ (show i + 1 < ms.length by omega)]
      exact h i (by omega)
  unfold isGoodRecordListAt IsGoodRecordList
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true,
    List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hlen, hj, ho, hd⟩
    have hjr := hjump.mp hj
    refine ⟨hlen, hjr, horder.mp ho, fun j hj1 hj2 => ?_⟩
    have := hd j (List.mem_range'_1.mpr ⟨hj1, by omega⟩)
    simpa only [decide_eq_true_iff,
      afterYesDebtAt_labels c fun m hm => ⟨hjr m hm, hN m hm⟩] using this
  · rintro ⟨hlen, hjr, ho, hd⟩
    refine ⟨hlen, hjump.mpr hjr, horder.mpr ho, fun j hj => ?_⟩
    obtain ⟨hj1, hj2⟩ := List.mem_range'_1.mp hj
    simpa only [decide_eq_true_iff,
      afterYesDebtAt_labels c fun m hm => ⟨hjr m hm, hN m hm⟩] using hd j hj1 (by omega)

/-- The cells of a list that ends at the cell `n` are at most `n`. -/
theorem le_of_mem_listsEndingAt {L : ℕ} {n : ℕ+} {l : List ℕ+} (hl : l ∈ listsEndingAt L n) :
    ∀ m ∈ l, (m : ℕ) ≤ n := by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  intro m hm
  rcases List.mem_append.mp hm with h | h
  · have := (mem_cellLists.mp hl').2 m h
    omega
  · rw [List.mem_singleton] at h
    rw [h]

/-- The search of the proof of Theorem 20 within a list `ℓ` of labels: "The algorithm takes the
cells `n = 1, 2, …` in turn and checks every list that ends at the cell `n`, that is, with
`m_k = n`, from the labels of the cells `1, …, n`". It goes through the cells of `ℓ` and takes, at
the first cell at which some list of `k - 1` cells ending there passes the check
(`isGoodRecordListAt`), the first such list; `none`, a request for more labels, if no list ending
at a cell of `ℓ` passes; and `[]` when no records are needed (`k ≤ 1`). -/
def goodRecordListAt (ℓ : List ℕ+) (Dτ δ : ℕ) (ys : List ℕ+) : Option (List ℕ+) :=
  if ys.length < 2 then some []
  else
    let n := (List.range ℓ.length).findIdx fun i =>
      (listsEndingAt (ys.length - 1) i.succPNat).any fun l => isGoodRecordListAt ℓ Dτ δ ys l
    if n < ℓ.length then
      (listsEndingAt (ys.length - 1) n.succPNat).find? fun l => isGoodRecordListAt ℓ Dτ δ ys l
    else none

/-- The records that the search finds within a list `ℓ` of labels lie among its cells. -/
theorem goodRecordListAt_cells {ℓ : List ℕ+} {Dτ δ : ℕ} {ys ms : List ℕ+}
    (h : goodRecordListAt ℓ Dτ δ ys = some ms) : ∀ m ∈ ms, (m : ℕ) ≤ ℓ.length := by
  unfold goodRecordListAt at h
  dsimp only at h
  split_ifs at h with hk hn
  · -- no records
    rw [← Option.some.inj h]
    simp
  · -- a list that ends at a cell of `ℓ`
    intro m hm
    have := le_of_mem_listsEndingAt (List.mem_of_find?_eq_some h) m hm
    rw [Nat.succPNat_coe] at this
    omega

/-- The search within the labels of the first `N` cells, when some list meets the conditions of the
search: when it finds a list, it is the list that `goodRecordList` finds, and it finds it once `N`
reaches the least cell at which such a list ends. Every list that ends at a cell `n ≤ N` has its
cells among the first `N` (`le_of_mem_listsEndingAt`), so its check is the conditions
(`isGoodRecordListAt_labels`). -/
theorem goodRecordListAt_labels (c : Equiv.Perm ℕ+) {Dτ δ : ℕ} {ys : List ℕ+}
    (hk : 2 ≤ ys.length)
    (hex : ∃ n : ℕ+, ∃ l ∈ listsEndingAt (ys.length - 1) n, IsGoodRecordList c Dτ δ ys l) :
    (∀ N ms, goodRecordListAt (labels c N) Dτ δ ys = some ms → ms = goodRecordList c Dτ δ ys) ∧
      ∃ N₀, ∀ N, N₀ ≤ N →
        goodRecordListAt (labels c N) Dτ δ ys = some (goodRecordList c Dτ δ ys) := by
  classical
  -- `goodRecordList` takes the first list that meets the conditions at the least cell `n₀` at
  -- which such a list ends
  have hgood : goodRecordList c Dτ δ ys = ((listsEndingAt (ys.length - 1) (PNat.find hex)).find?
      fun l => decide (IsGoodRecordList c Dτ δ ys l)).getD [] := by
    unfold goodRecordList
    rw [dite_eq_left ⟨hk, hex⟩]
  have hpos := (PNat.find hex).pos
  have hmin : ∀ j, j + 1 < (PNat.find hex : ℕ) →
      ¬ ∃ l ∈ listsEndingAt (ys.length - 1) j.succPNat, IsGoodRecordList c Dτ δ ys l :=
    fun j hj => PNat.find_min hex ((PNat.coe_lt_coe _ _).mp (by rw [Nat.succPNat_coe]; omega))
  -- the search within the labels of the first `N` cells finds it once `n₀ ≤ N`
  have hsearch : ∀ N, goodRecordListAt (labels c N) Dτ δ ys =
      if (PNat.find hex : ℕ) ≤ N then some (goodRecordList c Dτ δ ys) else none := by
    intro N
    -- the check of a list ending at a cell `n ≤ N` is the conditions of the search
    have hcheck : ∀ n : ℕ+, (n : ℕ) ≤ N → ∀ l ∈ listsEndingAt (ys.length - 1) n,
        isGoodRecordListAt (labels c N) Dτ δ ys l = decide (IsGoodRecordList c Dτ δ ys l) :=
      fun n hn l hl => Bool.eq_iff_iff.mpr ((isGoodRecordListAt_labels c fun m hm =>
        (le_of_mem_listsEndingAt hl m hm).trans hn).trans decide_eq_true_iff.symm)
    -- so the search finds a list at the cell `i + 1 ≤ N` exactly when one meets the conditions
    have hcell : ∀ i < N, ((listsEndingAt (ys.length - 1) i.succPNat).any fun l =>
        isGoodRecordListAt (labels c N) Dτ δ ys l) = true ↔
        ∃ l ∈ listsEndingAt (ys.length - 1) i.succPNat, IsGoodRecordList c Dτ δ ys l := by
      intro i hi
      rw [List.any_eq_true]
      refine exists_congr fun l => and_congr_right fun hl => ?_
      rw [hcheck _ (by rw [Nat.succPNat_coe]; omega) l hl, decide_eq_true_iff]
    unfold goodRecordListAt
    rw [ite_eq_right (show ¬ ys.length < 2 by omega)]
    dsimp only
    rw [length_labels]
    by_cases hN : (PNat.find hex : ℕ) ≤ N
    · -- the search finds the cell `n₀`, and there the first list that meets the conditions
      have hidx : (List.range N).findIdx (fun i => (listsEndingAt (ys.length - 1) i.succPNat).any
          fun l => isGoodRecordListAt (labels c N) Dτ δ ys l) = (PNat.find hex : ℕ) - 1 :=
        findIdx_range_eq (by omega)
          ((hcell _ (by omega)).mpr (by rw [succPNat_sub_one]; exact PNat.find_spec hex))
          fun j hj => Bool.eq_false_iff.mpr fun h => hmin j (by omega) ((hcell j (by omega)).mp h)
      rw [hidx, ite_eq_left (show (PNat.find hex : ℕ) - 1 < N by omega), ite_eq_left hN,
        succPNat_sub_one, List.find?_congr fun l hl => hcheck _ hN l hl, hgood]
      obtain ⟨l, hl, hlgood⟩ := PNat.find_spec hex
      have hsome : ((listsEndingAt (ys.length - 1) (PNat.find hex)).find? fun l =>
          decide (IsGoodRecordList c Dτ δ ys l)).isSome :=
        List.find?_isSome.mpr ⟨l, hl, decide_eq_true hlgood⟩
      obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.mp hsome
      rw [hl', Option.getD_some]
    · -- no list ending at a cell `n ≤ N` meets the conditions
      have hidx : (List.range N).findIdx (fun i => (listsEndingAt (ys.length - 1) i.succPNat).any
          fun l => isGoodRecordListAt (labels c N) Dτ δ ys l) = N :=
        findIdx_range_of_forall fun j hj => Bool.eq_false_iff.mpr fun h =>
          hmin j (by omega) ((hcell j hj).mp h)
      rw [hidx, ite_eq_right (lt_irrefl N), ite_eq_right hN]
  refine ⟨fun N ms hms => ?_, ⟨PNat.find hex, fun N hN => by rw [hsearch N, ite_eq_left hN]⟩⟩
  rw [hsearch N] at hms
  split_ifs at hms
  exact (Option.some.inj hms).symm

/-- The records that the search finds after a first "Yes" at the time `τ ≥ 1`, on `c` without an
identity tail, are jump records (`afterYesRecords_spec`, `afterYesRecords_eq_nil`). -/
theorem isJumpRecord_of_mem_afterYesRecords (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c)
    {τ : ℕ} (hτ : 1 ≤ τ) {m : ℕ+} (hm : m ∈ afterYesRecords c τ) : IsJumpRecord c m := by
  by_cases hk : 2 ≤ (firstYesStarts c τ).length
  · exact (afterYesRecords_spec c hc hτ hk).2.1 m hm
  · rw [afterYesRecords_eq_nil c (by omega)] at hm
    simp at hm

/-- The sixth paragraph of the proof of Theorem 20, "the records by the search, which ends", on `c`
without an identity tail, after a first "Yes" at the time `τ ≥ 1`: the search within the labels of
the first `N` cells, when it finds records, finds those that `afterYesRecords` finds, and it finds
them once `N` is large enough (`goodRecordListAt_labels`; a list that meets the conditions ends at
its last cell, `mem_listsEndingAt`). -/
theorem goodRecordListAt_afterYes (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) {τ : ℕ}
    (hτ : 1 ≤ τ) :
    (∀ N ms, goodRecordListAt (labels c N) (displacement (preYesMove (report c)) τ).toNat
        (debt (preYesMove (report c)) τ).toNat (firstYesStarts c τ) = some ms →
        ms = afterYesRecords c τ) ∧
      ∃ N₀, ∀ N, N₀ ≤ N → goodRecordListAt (labels c N)
        (displacement (preYesMove (report c)) τ).toNat (debt (preYesMove (report c)) τ).toNat
        (firstYesStarts c τ) = some (afterYesRecords c τ) := by
  by_cases hk : 2 ≤ (firstYesStarts c τ).length
  · -- a list that meets the conditions ends at its last cell
    have hgood := afterYesRecords_spec c hc hτ hk
    have hne : afterYesRecords c τ ≠ [] := fun h0 => by
      have := hgood.1
      rw [h0] at this
      simp at this
      omega
    have hex : ∃ n : ℕ+, ∃ l ∈ listsEndingAt ((firstYesStarts c τ).length - 1) n,
        IsGoodRecordList c (displacement (preYesMove (report c)) τ).toNat
          (debt (preYesMove (report c)) τ).toNat (firstYesStarts c τ) l :=
      ⟨_, _, by rw [← hgood.1, Nat.add_sub_cancel]; exact mem_listsEndingAt hne hgood.2.2.1, hgood⟩
    exact goodRecordListAt_labels c hk hex
  · -- no records are needed
    have hnil : ∀ N, goodRecordListAt (labels c N) (displacement (preYesMove (report c)) τ).toNat
        (debt (preYesMove (report c)) τ).toNat (firstYesStarts c τ) = some [] := fun N => by
      unfold goodRecordListAt
      rw [ite_eq_left (by omega)]
    rw [afterYesRecords_eq_nil c (by omega)]
    exact ⟨fun N ms hms => by rw [hnil N] at hms; exact (Option.some.inj hms).symm,
      ⟨0, fun N _ => hnil N⟩⟩

/-- The move at the time `t` of the walk through a plan (`planMove`, Definition 8), with the search
for the interval bounded by `t`: only the indices `y ≤ t` count, since the times of a plan increase
(`planMoveWithin_eq`). -/
def planMoveWithin (pD pδ : ℕ → ℕ) (t : ℕ) : ℤˣ :=
  if ∃ y ∈ List.range' 1 t, planTime pD pδ (y - 1) < t ∧
      t ≤ planTime pD pδ (y - 1) + (pδ y - pδ (y - 1)) ∧ (t - planTime pD pδ (y - 1)) % 2 = 0
  then -1 else 1

/-- The sixth paragraph of the proof of Theorem 20, "the walk's moves from the records and their
heights (Definition 8)": the walk through a plan makes the moves that `planMoveWithin` computes,
since an interval `T_{y-1} < t ≤ T_y` has `y ≤ t`, its start `T_{y-1}` being at least `y - 1`
(`planTime_strictMono`). -/
theorem planMoveWithin_eq {pD pδ : ℕ → ℕ} (hP : IsPlan pD pδ) (t : ℕ) :
    planMoveWithin pD pδ t = planMove pD pδ t := by
  have hge := (planTime_strictMono hP).id_le
  have hiff : (∃ y ∈ List.range' 1 t, planTime pD pδ (y - 1) < t ∧
      t ≤ planTime pD pδ (y - 1) + (pδ y - pδ (y - 1)) ∧ (t - planTime pD pδ (y - 1)) % 2 = 0) ↔
      ∃ y, 1 ≤ y ∧ planTime pD pδ (y - 1) < t ∧
        t ≤ planTime pD pδ (y - 1) + (pδ y - pδ (y - 1)) ∧ Even (t - planTime pD pδ (y - 1)) := by
    constructor
    · rintro ⟨y, hy, hlt, hle, hev⟩
      exact ⟨y, (List.mem_range'_1.mp hy).1, hlt, hle, Nat.even_iff.mpr hev⟩
    · rintro ⟨y, hy, hlt, hle, hev⟩
      have : y - 1 ≤ planTime pD pδ (y - 1) := hge (y - 1)
      exact ⟨y, List.mem_range'_1.mpr ⟨hy, by omega⟩, hlt, hle, Nat.even_iff.mp hev⟩
  unfold planMoveWithin planMove
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (hiff.mp h₁) h₂
  · exact absurd (hiff.mpr h₂) h₁
  · rfl

/-- The displacement `D_τ` of the walk before the first "Yes", read from a list `ℓ` of labels. -/
def preYesDispAt (ℓ : List ℕ+) (τ : ℕ) : ℤ :=
  dispOfList (preYesDisps (labelReports ℓ) τ) τ

/-- The plan after a first "Yes" at the time `τ` on `c`: `D_τ`, the debt `δ`, the starts of `S_τ`
and the records that the search finds, the data of `afterYesPlanDisp` and `afterYesPlanDebt`. -/
noncomputable def afterYesPlan (c : Equiv.Perm ℕ+) (τ : ℕ) : ℕ × ℕ × List ℕ+ × List ℕ+ :=
  ((displacement (preYesMove (report c)) τ).toNat, (debt (preYesMove (report c)) τ).toNat,
    firstYesStarts c τ, afterYesRecords c τ)

/-- The plan after a first "Yes" at the time `τ`, read from a list `ℓ` of labels (the sixth
paragraph of the proof of Theorem 20: "After it, `S_τ` and the guesses are computed by Lemma 17, the
records by the search, which ends"): `D_τ` and the debt `δ = τ - D_τ` of the walk before the first
"Yes" read from `ℓ`; the starts `y_1 < ⋯ < y_k` of `S_τ` from an algorithm `G` with the property of
Lemma 17's statement, run on the initial segments of `ℓ`; and the records from the search within
`ℓ` (`goodRecordListAt`). `none`, a request for more labels, while `G` or the search needs more. An
answer of `G` that `S_τ` is infinite reads as no start, a placeholder on which no compared statement
relies: after a "Yes", `S_τ` is finite. -/
def afterYesPlanAt (G : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))) (τ : ℕ)
    (ℓ : List ℕ+) : Option (ℕ × ℕ × List ℕ+ × List ℕ+) :=
  (answerWithin G (firstYesInput (preYesDisps (labelReports ℓ) τ) τ) ℓ).bind fun v =>
    (goodRecordListAt ℓ (preYesDispAt ℓ τ).toNat ((τ : ℤ) - preYesDispAt ℓ τ).toNat
      (v.getD [])).map fun ms =>
        ((preYesDispAt ℓ τ).toNat, ((τ : ℤ) - preYesDispAt ℓ τ).toNat, v.getD [], ms)

/-- The plan after a first "Yes" at the time `τ ≥ 1`, read from the labels of `c` without an
identity tail: whenever it is found on the labels of the first `N ≥ 3τ` cells, it is the plan on
`c`, its records among these cells; and it is found once `N` is large enough. The walk before the
first "Yes" read from the labels is `c`'s (`preYesDisps_labels`), `G` answers the starts of `S_τ`
(`answer_firstYesInput`, through `answer_eq_of_answerWithin` and `answerWithin_labels_of_le`), and
the search finds the records (`goodRecordListAt_afterYes`, `goodRecordListAt_cells`). -/
theorem afterYesPlanAt_labels {G : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))}
    (hG : IsGuessAlgorithm G) {c : Equiv.Perm ℕ+} (hc : ¬ HasIdentityTail c) {τ : ℕ}
    (hτ : 1 ≤ τ) :
    (∀ N p, 3 * τ ≤ N → afterYesPlanAt G τ (labels c N) = some p →
      p = afterYesPlan c τ ∧ ∀ m ∈ afterYesRecords c τ, (m : ℕ) ≤ N) ∧
    ∃ N₀, ∀ N, N₀ ≤ N → afterYesPlanAt G τ (labels c N) = some (afterYesPlan c τ) := by
  obtain ⟨hsound, N₁, hN₁⟩ := goodRecordListAt_afterYes c hc hτ
  have hans := answer_firstYesInput hG c hτ
  -- read from the labels of at least `3τ` cells, the walk before the first "Yes" is `c`'s
  have hplan : ∀ N, 3 * τ ≤ N → afterYesPlanAt G τ (labels c N) =
      (answerWithin G (firstYesInput (preYesDisps (report c) τ) τ) (labels c N)).bind fun v =>
        (goodRecordListAt (labels c N) (displacement (preYesMove (report c)) τ).toNat
          (debt (preYesMove (report c)) τ).toNat (v.getD [])).map fun ms =>
            ((displacement (preYesMove (report c)) τ).toNat,
              (debt (preYesMove (report c)) τ).toNat, v.getD [], ms) := fun N hN => by
    have hD : preYesDispAt (labels c N) τ = displacement (preYesMove (report c)) τ := by
      rw [preYesDispAt, preYesDisps_labels c hN, dispOfList_preYesDisps _ le_rfl]
    rw [afterYesPlanAt, preYesDisps_labels c hN, hD]
    rfl
  refine ⟨fun N p hN hp => ?_, ?_⟩
  · -- `G` answered `S_τ`, and the search the records of `c`, among the first `N` cells
    rw [hplan N hN] at hp
    obtain ⟨v, hv, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain rfl : v = some (firstYesStarts c τ) :=
      Option.some.inj ((answer_eq_of_answerWithin hv).symm.trans hans)
    rw [Option.getD_some] at hms ⊢
    have hcells := goodRecordListAt_cells hms
    rw [length_labels] at hcells
    obtain rfl := hsound N ms hms
    exact ⟨rfl, hcells⟩
  · -- `G` answers from some `N₂` on, and the search from `N₁` on
    obtain ⟨N₂, hN₂, -, hmin₂⟩ := answer_eq_of_isSome (exists_isSome_of_answer_eq_some hans)
    rw [hans] at hN₂
    refine ⟨max (3 * τ) (max N₁ N₂), fun N hN => ?_⟩
    rw [hplan N (by omega), answerWithin_labels_of_le hN₂.symm hmin₂ (by omega)]
    simp only [Option.bind_some, Option.getD_some]
    rw [hN₁ N (by omega)]
    rfl

/-- The move at the time `s` of the strategy of Theorem 20 along the history `h`, read from a list
`ℓ` of labels with the plan `p` after the first "Yes" (`afterYesPlanAt`): after the time
`τ = h.idxOf true + 1` of the first "Yes" of `h`, the walk through the plan, its moves found by a
bounded search (`planMoveWithin`) and its debts read from `ℓ` (`afterYesDebtAt`); and the walk
before the first "Yes" read from `ℓ` up to `τ`, or at every time if `h` has no "Yes". -/
def adaptOnceMoveAt (ℓ : List ℕ+) (h : List Bool) (p : ℕ × ℕ × List ℕ+ × List ℕ+) (s : ℕ) : ℤˣ :=
  if true ∈ h ∧ h.idxOf true + 1 < s then
    planMoveWithin (afterYesDisp p.1 p.2.2.1 p.2.2.2) (afterYesDebtAt ℓ p.2.1 p.2.2.1 p.2.2.2) s
  else preYesMove (labelReports ℓ) s

/-- Read from the labels of the first `N ≥ 3(t + 1)` cells of `c` without an identity tail, with
the plan on `c` after the first "Yes" of the history `h` of length `t` when it has one, its records
among these cells, the moves of the strategy through the time `t + 1` are those of `adaptOnce c`:
before the first "Yes" by `preYesMove_labels`, and after it since the debts read from the labels
are the planned ones (`afterYesDebtAt_labels`) and the bounded search finds the plan's moves
(`planMoveWithin_eq`, `isPlan_afterYes`). -/
theorem adaptOnceMoveAt_labels {c : Equiv.Perm ℕ+} (hc : ¬ HasIdentityTail c) {h : List Bool}
    {N : ℕ} (hN : 3 * (h.length + 1) ≤ N) {p : ℕ × ℕ × List ℕ+ × List ℕ+}
    (hp : true ∈ h → p = afterYesPlan c (h.idxOf true + 1) ∧
      ∀ m ∈ afterYesRecords c (h.idxOf true + 1), (m : ℕ) ≤ N)
    {s : ℕ} (hs : s ≤ h.length + 1) :
    adaptOnceMoveAt (labels c N) h p s = adaptOnceMoves c h s := by
  unfold adaptOnceMoveAt adaptOnceMoves
  by_cases hmem : true ∈ h
  · obtain ⟨rfl, hcells⟩ := hp hmem
    have hτ1 : 1 ≤ h.idxOf true + 1 := Nat.succ_pos _
    rw [ite_eq_left hmem, adaptOnceWalk]
    by_cases hτs : h.idxOf true + 1 < s
    · -- after the first "Yes": the walk through the plan, with the debts read from the labels
      rw [ite_eq_left ⟨hmem, hτs⟩, ite_eq_right (show ¬ s ≤ h.idxOf true + 1 by omega)]
      have hdebt : afterYesDebtAt (labels c N)
          (debt (preYesMove (report c)) (h.idxOf true + 1)).toNat
          (firstYesStarts c (h.idxOf true + 1)) (afterYesRecords c (h.idxOf true + 1)) =
          afterYesPlanDebt c (h.idxOf true + 1) :=
        funext (afterYesDebtAt_labels c fun m hm =>
          ⟨isJumpRecord_of_mem_afterYesRecords c hc hτ1 hm, hcells m hm⟩)
      simp only [afterYesPlan]
      rw [hdebt]
      exact planMoveWithin_eq (isPlan_afterYes c hc hτ1) s
    · -- up to the first "Yes": the walk before it, read from the labels
      rw [ite_eq_right fun h' => hτs h'.2, ite_eq_left (show s ≤ h.idxOf true + 1 by omega)]
      exact preYesMove_labels c hN hs
  · rw [ite_eq_right fun h' => hmem h'.1, ite_eq_right hmem]
    exact preYesMove_labels c hN hs

/-- Lemma 17's input along a history `h` of length `t`, read from a list `ℓ` of labels with the plan
`p`: the pairs `(D_s, ρ_s)`, `s = 1, …, t`, of the strategy's displacements read from `ℓ`
(`adaptOnceMoveAt`) and of the reports of `h`. -/
def guessInputAt (ℓ : List ℕ+) (h : List Bool) (p : ℕ × ℕ × List ℕ+ × List ℕ+) :
    List (ℤ × Bool) :=
  ((List.range h.length).map fun r => displacement (adaptOnceMoveAt ℓ h p) (r + 1)).zip h

/-- Lemma 17's input along a history `h` of length `t` for the strategy of Theorem 20 on `c`: the
pairs `(D_s, ρ_s)`, `s = 1, …, t`, of its displacements along `h` and of the reports of `h`. -/
noncomputable def adaptOnceInput (c : Equiv.Perm ℕ+) (h : List Bool) : List (ℤ × Bool) :=
  ((List.range h.length).map fun r => displacement (adaptOnceMoves c h) (r + 1)).zip h

/-- Read from labels on which the moves through the time `t` are the strategy's, Lemma 17's input
along `h` is the strategy's. -/
theorem guessInputAt_eq {c : Equiv.Perm ℕ+} {ℓ : List ℕ+} {h : List Bool}
    {p : ℕ × ℕ × List ℕ+ × List ℕ+}
    (hmoves : ∀ s, 1 ≤ s → s ≤ h.length → adaptOnceMoveAt ℓ h p s = adaptOnceMoves c h s) :
    guessInputAt ℓ h p = adaptOnceInput c h := by
  unfold guessInputAt adaptOnceInput
  congr 1
  exact List.map_congr_left fun r hr => displacement_congr fun s hs1 hs =>
    hmoves s hs1 (by rw [List.mem_range] at hr; omega)

/-- Lemma 17's `S_t` on `adaptOnceInput` is the set that the strategy computes from `h`. -/
theorem consistentStartsOfHistory_adaptOnceInput (c : Equiv.Perm ℕ+) (h : List Bool) :
    consistentStartsOfHistory c (fun s => (adaptOnceInput c h).unzip.1.getD (s - 1) 0)
        (adaptOnceInput c h).unzip.2 =
      consistentStartsOfHistory c (displacement (adaptOnceMoves c h)) h := by
  have hunzip : (adaptOnceInput c h).unzip =
      ((List.range h.length).map fun r => displacement (adaptOnceMoves c h) (r + 1), h) :=
    List.unzip_zip (by simp)
  rw [hunzip]
  dsimp only
  unfold consistentStartsOfHistory
  refine consistentStarts_congr fun s hs1 hst => ⟨?_, rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show s - 1 < h.length by
    omega), Option.map_some, Option.getD_some, Nat.sub_add_cancel hs1]

/-- The element of an answer `[z]` of Lemma 17's algorithm, and `none` for every other answer. -/
def singletonOf (v : Option (List ℕ+)) : Option ℕ+ :=
  v.bind fun l => if l.length = 1 then l.head? else none

/-- `singletonOf` finds `z` exactly in the answer `[z]`. -/
theorem singletonOf_eq_some {v : Option (List ℕ+)} {z : ℕ+} :
    singletonOf v = some z ↔ v = some [z] := by
  constructor
  · intro hv
    obtain ⟨l, rfl, hl⟩ := Option.bind_eq_some_iff.mp hv
    split_ifs at hl with hlen
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    rw [List.head?_cons, Option.some.injEq] at hl
    rw [hl]
  · rintro rfl
    rfl

/-- The action of the algorithm of Theorem 20 at a history `h` of length `t`, read from a list `ℓ`
of labels with the plan `p`, given Lemma 17's answer `v` on its input along `h`: the guess
`z + D_t` if `v` is `[z]` ("He guesses at the first time Lemma 17 finds a singleton"), and
otherwise its move `d_{t+1}`. -/
def adaptOnceActionAt (ℓ : List ℕ+) (h : List Bool) (p : ℕ × ℕ × List ℕ+ × List ℕ+)
    (v : Option (List ℕ+)) : Action :=
  (singletonOf v).elim (.move (adaptOnceMoveAt ℓ h p (h.length + 1))) fun z =>
    .guess (((z : ℤ) + displacement (adaptOnceMoveAt ℓ h p) h.length).toNat.toPNat')

/-- The algorithm of the proof of Theorem 20 (its sixth paragraph), a rule (Definition 16) from
report histories to actions, for an algorithm `G` with the property of Lemma 17's statement. At a
history `h` of length `t`, it asks for the labels of the first `3(t + 1)` cells, which the walk
before the first "Yes" reads up to the time `t + 1` (`preYesMove_labels`); if `h` has a "Yes", it
computes the plan after the first one (`afterYesPlanAt`), and otherwise it needs none (the plan
`(0, 0, [], [])` is a placeholder on which no compared statement relies, which `adaptOnceMoveAt`
does not read); it then runs `G` on the pairs `(D_s, ρ_s)`, `s = 1, …, t`, of its displacements
and the reports of `h` (`guessInputAt`), and acts (`adaptOnceActionAt`). It answers `none`, a
request for more labels, while the list is too short. -/
def adaptOnceRule (G : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))) (h : List Bool)
    (ℓ : List ℕ+) : Option Action :=
  if 3 * (h.length + 1) ≤ ℓ.length then
    (if true ∈ h then afterYesPlanAt G (h.idxOf true + 1) ℓ else some (0, 0, [], [])).bind fun p =>
      (answerWithin G (guessInputAt ℓ h p) ℓ).map (adaptOnceActionAt ℓ h p)
  else none

/-- "Each action is computed from finitely many labels … so it answers every report history" (the
sixth paragraph of the proof of Theorem 20), on `c` without an identity tail: at every history `h`,
the algorithm answers on the labels of the first `N` cells once `N` reaches `3(t + 1)`, the cells at
which the plan after the first "Yes" is found (`afterYesPlanAt_labels`), and those on which `G`
answers on the strategy's input along `h`; where no move is planned, the walk steps right, so the
plan gives a move at every time. -/
theorem adaptOnceRule_answers {G : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))}
    (hG : IsGuessAlgorithm G) {c : Equiv.Perm ℕ+} (hc : ¬ HasIdentityTail c) (h : List Bool) :
    ∃ N, (adaptOnceRule G h (labels c N)).isSome := by
  -- `G` answers on the strategy's input along `h` from some `N₂` on
  obtain ⟨v, hv, -⟩ := hG c (adaptOnceInput c h)
  obtain ⟨N₂, hN₂, -, hmin₂⟩ := answer_eq_of_isSome (exists_isSome_of_answer_eq_some hv)
  rw [hv] at hN₂
  -- the plan after the first "Yes" is found from some `N₁` on
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, true ∈ h → ∀ N, N₁ ≤ N →
      afterYesPlanAt G (h.idxOf true + 1) (labels c N) =
        some (afterYesPlan c (h.idxOf true + 1)) := by
    by_cases hmem : true ∈ h
    · obtain ⟨N₁, hN₁⟩ := (afterYesPlanAt_labels hG hc (τ := h.idxOf true + 1) (by omega)).2
      exact ⟨N₁, fun _ => hN₁⟩
    · exact ⟨0, fun h' => absurd h' hmem⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max (3 * (h.length + 1)) (max N₁ N₂) := ⟨_, rfl⟩
  have hN3 : 3 * (h.length + 1) ≤ N := by omega
  -- the plan found on the labels of the first `N` cells, with its records among them
  obtain ⟨p, hp, hplan⟩ : ∃ p, (if true ∈ h then afterYesPlanAt G (h.idxOf true + 1) (labels c N)
      else some (0, 0, [], [])) = some p ∧ (true ∈ h → p = afterYesPlan c (h.idxOf true + 1) ∧
        ∀ m ∈ afterYesRecords c (h.idxOf true + 1), (m : ℕ) ≤ N) := by
    by_cases hmem : true ∈ h
    · have hfound := hN₁ hmem N (by omega)
      have hidx := List.idxOf_lt_length_iff.mpr hmem
      exact ⟨_, by rw [ite_eq_left hmem, hfound], fun _ =>
        ⟨rfl, ((afterYesPlanAt_labels hG hc (by omega)).1 N _ (by omega) hfound).2⟩⟩
    · exact ⟨_, by rw [ite_eq_right hmem], fun h' => absurd h' hmem⟩
  -- so the input along `h` read from the labels is the strategy's, and `G` answers on it
  have hinput := guessInputAt_eq (c := c) (ℓ := labels c N) (h := h) (p := p) fun s _ hs =>
    adaptOnceMoveAt_labels hc hN3 hplan (by omega)
  refine ⟨N, ?_⟩
  unfold adaptOnceRule
  rw [length_labels, ite_eq_left hN3, hp, Option.bind_some]
  rw [hinput, answerWithin_labels_of_le hN₂.symm hmin₂ (by omega)]
  rfl

/-- The algorithm of Theorem 20, run on the labels of the first `N` cells of `c` without an identity
tail: whenever it answers at a history `h`, it answers the action of the strategy `adaptOnce c`. The
list holds the cells that the walk before the first "Yes" reads, the plan found is the plan on `c`
(`afterYesPlanAt_labels`), so the moves read from the labels are the strategy's
(`adaptOnceMoveAt_labels`) and so is `G`'s input (`guessInputAt_eq`); `G`'s answer is `[z]` exactly
when `S_t = {z}` (Lemma 17's statement), when the strategy guesses `z + D_t`, and otherwise both
move by `d_{t+1}`. -/
theorem adaptOnceRule_labels {G : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))}
    (hG : IsGuessAlgorithm G) {c : Equiv.Perm ℕ+} (hc : ¬ HasIdentityTail c) (h : List Bool)
    {N : ℕ} {w : Action} (hw : adaptOnceRule G h (labels c N) = some w) : w = adaptOnce c h := by
  unfold adaptOnceRule at hw
  rw [length_labels] at hw
  by_cases hN3 : 3 * (h.length + 1) ≤ N
  swap
  · rw [ite_eq_right hN3] at hw
    cases hw
  rw [ite_eq_left hN3] at hw
  obtain ⟨p, hp, hw⟩ := Option.bind_eq_some_iff.mp hw
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hw
  -- the plan found is the plan on `c`, so the moves read from the labels are the strategy's
  have hplan : true ∈ h → p = afterYesPlan c (h.idxOf true + 1) ∧
      ∀ m ∈ afterYesRecords c (h.idxOf true + 1), (m : ℕ) ≤ N := fun hmem => by
    rw [ite_eq_left hmem] at hp
    have hidx := List.idxOf_lt_length_iff.mpr hmem
    exact (afterYesPlanAt_labels hG hc (by omega)).1 N p (by omega) hp
  have hmoves : ∀ s, s ≤ h.length + 1 →
      adaptOnceMoveAt (labels c N) h p s = adaptOnceMoves c h s :=
    fun s hs => adaptOnceMoveAt_labels hc hN3 hplan hs
  rw [guessInputAt_eq fun s _ hs => hmoves s (by omega)] at hv
  -- `G`'s answer on the strategy's input is `[z]` exactly when `S_t = {z}`
  obtain ⟨v', hv', -, -, hsing⟩ := hG c (adaptOnceInput c h)
  rw [answer_eq_of_answerWithin hv, Option.some.injEq] at hv'
  subst hv'
  rw [consistentStartsOfHistory_adaptOnceInput] at hsing
  have hD : displacement (adaptOnceMoveAt (labels c N) h p) h.length =
      displacement (adaptOnceMoves c h) h.length :=
    displacement_congr fun s _ hs => hmoves s (by omega)
  unfold adaptOnceActionAt
  rcases hsv : singletonOf v with _ | z
  · -- `S_t` is not a singleton: both move by `d_{t+1}`
    have hnot : ¬ ∃ z, consistentStartsOfHistory c (displacement (adaptOnceMoves c h)) h = {z} :=
      fun ⟨z, hz⟩ => by
        have := singletonOf_eq_some.mpr ((hsing z).mp hz)
        rw [hsv] at this
        cases this
    show Action.move _ = adaptOnce c h
    dsimp only [adaptOnce]
    rw [dite_eq_right hnot, hmoves _ le_rfl]
  · -- `S_t = {z}`: both guess `z + D_t`
    have hz := (hsing z).mpr (singletonOf_eq_some.mp hsv)
    have hS : ∃ z', consistentStartsOfHistory c (displacement (adaptOnceMoves c h)) h = {z'} :=
      ⟨z, hz⟩
    have hchoose : Classical.choose hS = z :=
      Set.singleton_eq_singleton_iff.mp ((Classical.choose_spec hS).symm.trans hz)
    show Action.guess _ = adaptOnce c h
    dsimp only [adaptOnce]
    rw [dite_eq_left hS, hchoose, hD]

/-- The algorithm of Theorem 20 computes the strategy `adaptOnce c` (Definition 16), for every `c`
without an identity tail: it answers every history (`adaptOnceRule_answers`), and on every list of
labels on which it answers, it answers the strategy's action (`adaptOnceRule_labels`), so its
answer, its value for the least `N` of Definition 16, is that action (`answer_eq_some_of_sound`). -/
theorem answer_adaptOnceRule {G : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))}
    (hG : IsGuessAlgorithm G) {c : Equiv.Perm ℕ+} (hc : ¬ HasIdentityTail c) (h : List Bool) :
    answer (adaptOnceRule G) c h = some (adaptOnce c h) :=
  answer_eq_some_of_sound (adaptOnceRule_answers hG hc h) fun _ _ hw =>
    adaptOnceRule_labels hG hc h hw

/-! ## The algorithm is computable -/

/-- Computability bookkeeping: the reports read from a list of labels are primitive recursive. -/
theorem primrec_labelReports :
    Primrec fun x : List ℕ+ × ℤ × ℕ => labelReports x.1 x.2.1 x.2.2 :=
  (Primrec.option_getD.comp primrec_reportAt (Primrec.const false)).of_eq fun _ => rfl

/-- Computability bookkeeping: reading a displacement from the list of a walk's displacements is
primitive recursive. -/
theorem primrec_dispOfList : Primrec₂ dispOfList := by
  unfold dispOfList
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const (0 : ℤ))
    ((Primrec.list_getD (0 : ℤ)).comp Primrec.fst
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))

/-- Computability bookkeeping: the step of the walk before the first "Yes", read from a list `ℓ` of
labels and from the list `Ds` of the walk's displacements so far, is primitive recursive: its
conditions are bounded checks. -/
theorem primrec_preYesTurns :
    Primrec fun x : List ℕ+ × ℕ × List ℤ =>
      preYesTurns (labelReports x.1) x.2.1 (dispOfList x.2.2) := by
  -- the time `t`, and the displacements `D_s` read from `Ds`
  have ht : Primrec fun x : List ℕ+ × ℕ × List ℤ => x.2.1 := Primrec.fst.comp Primrec.snd
  have hD : Primrec₂ fun (x : List ℕ+ × ℕ × List ℤ) (s : ℕ) => dispOfList x.2.2 s :=
    primrec_dispOfList.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  -- the start `z` reports "Yes" at the read `s`
  have hrep : PrimrecRel fun (s : ℕ) (q : ℕ × (List ℕ+ × ℕ × List ℤ)) =>
      labelReports q.2.1 ((q.1 : ℤ) + dispOfList q.2.2.2 s) s = true :=
    Primrec.eq.comp (primrec_labelReports.comp (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.pair (primrec_int_add.comp (primrec_int_natCast.comp (Primrec.fst.comp Primrec.snd))
        (hD.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)) Primrec.fst))) (Primrec.const true)
  -- at some read `s ≤ t` so far
  have hread : PrimrecRel fun (z : ℕ) (x : List ℕ+ × ℕ × List ℤ) =>
      ∃ s ∈ List.range' 1 x.2.1, labelReports x.1 ((z : ℤ) + dispOfList x.2.2 s) s = true :=
    (PrimrecRel.exists_mem_list hrep).comp
      (primrec_list_range'.comp (Primrec.const 1) (ht.comp Primrec.snd)) Primrec.id
  -- every start `z ≤ δ - 1`, for the debt `δ = t - D_t`
  have hall : PrimrecPred fun x : List ℕ+ × ℕ × List ℤ =>
      ∀ z ∈ List.range' 1 (((x.2.1 : ℤ) - dispOfList x.2.2 x.2.1).toNat - 1),
        ∃ s ∈ List.range' 1 x.2.1, labelReports x.1 ((z : ℤ) + dispOfList x.2.2 s) s = true :=
    (PrimrecRel.forall_mem_list hread).comp (primrec_list_range'.comp (Primrec.const 1)
      (Primrec.nat_sub.comp (primrec_sub_int_toNat.comp ht (hD.comp Primrec.id ht))
        (Primrec.const 1))) Primrec.id
  have hturn : PrimrecPred fun x : List ℕ+ × ℕ × List ℤ =>
      1 ≤ x.2.1 ∧ dispOfList x.2.2 x.2.1 = dispOfList x.2.2 (x.2.1 - 1) + 1 ∧
        ∀ z ∈ List.range' 1 (((x.2.1 : ℤ) - dispOfList x.2.2 x.2.1).toNat - 1),
          ∃ s ∈ List.range' 1 x.2.1, labelReports x.1 ((z : ℤ) + dispOfList x.2.2 s) s = true :=
    PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 1) ht)
      (PrimrecPred.and (Primrec.eq.comp (hD.comp Primrec.id ht)
        (primrec_int_add.comp (hD.comp Primrec.id (Primrec.nat_sub.comp ht (Primrec.const 1)))
          (Primrec.const 1))) hall)
  classical
  exact hturn.decide.of_eq fun x => by rw [preYesTurns, decide_eq_decide]

/-- The displacements of the walk before the first "Yes" as a recursion on the time, the form that
`Primrec.nat_rec` computes. -/
theorem preYesDisps_eq_rec (rep : ℤ → ℕ → Bool) (t : ℕ) :
    preYesDisps rep t = t.rec (motive := fun _ => List ℤ) [] fun s Ds =>
      Ds ++ [dispOfList Ds s + if preYesTurns rep s (dispOfList Ds) then -1 else 1] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [preYesDisps, ih]

/-- Computability bookkeeping: the displacements of the walk before the first "Yes", read from a
list of labels, are primitive recursive, one time after another (`Primrec.nat_rec`). -/
theorem primrec_preYesDisps :
    Primrec₂ fun (ℓ : List ℕ+) (t : ℕ) => preYesDisps (labelReports ℓ) t := by
  have hstep : Primrec₂ fun (ℓ : List ℕ+) (sD : ℕ × List ℤ) => sD.2 ++
      [dispOfList sD.2 sD.1 +
        if preYesTurns (labelReports ℓ) sD.1 (dispOfList sD.2) then -1 else 1] :=
    Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
      (primrec_int_add.comp (primrec_dispOfList.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.fst.comp Primrec.snd))
        (Primrec.ite (Primrec.eq.comp primrec_preYesTurns (Primrec.const true))
          (Primrec.const (-1)) (Primrec.const 1)))
  exact (Primrec.nat_rec (Primrec.const []) hstep).of_eq fun ℓ t =>
    (preYesDisps_eq_rec (labelReports ℓ) t).symm

/-- Computability bookkeeping: the moves of the walk before the first "Yes", read from a list of
labels, are primitive recursive, as the integers `±1` (the sixth paragraph of the proof of Theorem
20: "Before the first "Yes" the moves are computed as in the first paragraph"). -/
theorem primrec_preYesMove :
    Primrec₂ fun (ℓ : List ℕ+) (t : ℕ) => ((preYesMove (labelReports ℓ) t : ℤˣ) : ℤ) := by
  have hc : PrimrecPred fun x : List ℕ+ × ℕ => 1 ≤ x.2 ∧ preYesTurns (labelReports x.1) (x.2 - 1)
      (dispOfList (preYesDisps (labelReports x.1) (x.2 - 1))) = true :=
    PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 1) Primrec.snd)
      (Primrec.eq.comp (primrec_preYesTurns.comp (Primrec.pair Primrec.fst
        (Primrec.pair (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
          (primrec_preYesDisps.comp Primrec.fst
            (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))))) (Primrec.const true))
  refine (Primrec.ite hc (Primrec.const (-1 : ℤ)) (Primrec.const 1)).of_eq fun x => ?_
  dsimp only
  rw [preYesMove]
  by_cases h : 1 ≤ x.2 ∧ preYesTurns (labelReports x.1) (x.2 - 1)
      (dispOfList (preYesDisps (labelReports x.1) (x.2 - 1))) = true
  · rw [ite_eq_left h, ite_eq_left h]
    simp
  · rw [ite_eq_right h, ite_eq_right h]
    simp

/-- Computability bookkeeping: the displacement `D_τ` of the walk before the first "Yes", read from
a list of labels, is primitive recursive. -/
theorem primrec_preYesDispAt : Primrec₂ preYesDispAt :=
  (primrec_dispOfList.comp primrec_preYesDisps Primrec.snd).of_eq fun _ => rfl

/-- Computability bookkeeping: Lemma 17's input for `S_τ` is primitive recursive. -/
theorem primrec_firstYesInput : Primrec₂ firstYesInput := by
  have hentry : Primrec₂ fun (p : List ℤ × ℕ) (r : ℕ) =>
      (dispOfList p.1 (r + 1), decide (r + 1 = p.2)) :=
    Primrec.pair (primrec_dispOfList.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.succ.comp Primrec.snd))
      (Primrec.eq.decide.comp (Primrec.succ.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.snd) hentry).of_eq fun _ => rfl

/-- The enumeration of the search as a recursion on the number of cells, the form that
`Primrec.nat_rec` computes. -/
theorem cellLists_eq_rec (n L : ℕ) :
    cellLists n L = L.rec (motive := fun _ => List (List ℕ+)) [[]] fun _ ls =>
      ls.flatMap fun l => (List.range n).map fun i => l ++ [i.succPNat] := by
  induction L with
  | zero => rfl
  | succ L ih => rw [cellLists, ih]

/-- Computability bookkeeping: the enumeration of the search is primitive recursive. -/
theorem primrec_cellLists : Primrec₂ cellLists := by
  have hcell : Primrec₂ fun (x : ℕ × ℕ × List (List ℕ+)) (l : List ℕ+) =>
      (List.range x.1).map fun i => l ++ [i.succPNat] :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst) (primrec_succPNat.comp Primrec.snd))
  have hstep : Primrec₂ fun (n : ℕ) (Lls : ℕ × List (List ℕ+)) =>
      Lls.2.flatMap fun l => (List.range n).map fun i => l ++ [i.succPNat] :=
    Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) hcell
  exact (Primrec.nat_rec (Primrec.const [[]]) hstep).of_eq fun n L => (cellLists_eq_rec n L).symm

/-- Computability bookkeeping: the lists that end at a cell are primitive recursive. -/
theorem primrec_listsEndingAt : Primrec₂ listsEndingAt := by
  have hend : Primrec₂ fun (x : ℕ × ℕ+) (l : List ℕ+) => l ++ [x.2] :=
    Primrec.list_concat.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  exact (Primrec.list_map (primrec_cellLists.comp
      (Primrec.nat_sub.comp (primrec_pnat_val.comp Primrec.snd) (Primrec.const 1))
      (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))) hend).of_eq fun _ => rfl

/-- The planned displacements of the walk after the first "Yes" as a recursion on the index, the
form that `Primrec.nat_rec` computes. -/
theorem afterYesDisp_eq_rec (Dτ : ℕ) (ys ms : List ℕ+) (j : ℕ) :
    afterYesDisp Dτ ys ms j = j.rec (motive := fun _ => ℕ) Dτ fun i D =>
      if i < ms.length then (ms.getD i 1 : ℕ) - ys.getD (i + 1) 1 else D + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [afterYesDisp, ih]

/-- Computability bookkeeping: the planned displacements of the walk after the first "Yes" are
primitive recursive. -/
theorem primrec_afterYesDisp :
    Primrec₂ fun (a : ℕ × List ℕ+ × List ℕ+) (j : ℕ) => afterYesDisp a.1 a.2.1 a.2.2 j := by
  have hstep : Primrec₂ fun (a : ℕ × List ℕ+ × List ℕ+) (iD : ℕ × ℕ) =>
      if iD.1 < a.2.2.length then
        ((a.2.2.getD iD.1 1 : ℕ+) : ℕ) - ((a.2.1.getD (iD.1 + 1) 1 : ℕ+) : ℕ)
      else iD.2 + 1 :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.nat_sub.comp
        (primrec_pnat_val.comp ((Primrec.list_getD 1).comp
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)))
        (primrec_pnat_val.comp ((Primrec.list_getD 1).comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))))
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.nat_rec Primrec.fst hstep).of_eq fun a j => (afterYesDisp_eq_rec _ _ _ j).symm

/-- Computability bookkeeping: the debt `δ̂` of a record for a start, read from a list of labels, is
primitive recursive. -/
theorem primrec_recordDebtAt :
    Primrec fun x : List ℕ+ × ℕ+ × ℕ+ => recordDebtAt x.1 x.2.1 x.2.2 :=
  (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div.comp (Primrec.nat_add.comp
    (primrec_heightAt.comp Primrec.fst (primrec_pnat_val.comp (Primrec.fst.comp Primrec.snd)))
    (primrec_pnat_val.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 2))).of_eq
    fun _ => rfl

/-- The planned debts read from a list of labels as a recursion on the index, the form that
`Primrec.nat_rec` computes. -/
theorem afterYesDebtAt_eq_rec (ℓ : List ℕ+) (δ : ℕ) (ys ms : List ℕ+) (j : ℕ) :
    afterYesDebtAt ℓ δ ys ms j = j.rec (motive := fun _ => ℕ) δ fun i D =>
      if i < ms.length then recordDebtAt ℓ (ms.getD i 1) (ys.getD (i + 1) 1) else D := by
  induction j with
  | zero => rfl
  | succ j ih => rw [afterYesDebtAt, ih]

/-- Computability bookkeeping: the planned debts of the walk after the first "Yes", read from a list
of labels, are primitive recursive. -/
theorem primrec_afterYesDebtAt :
    Primrec₂ fun (a : List ℕ+ × ℕ × List ℕ+ × List ℕ+) (j : ℕ) =>
      afterYesDebtAt a.1 a.2.1 a.2.2.1 a.2.2.2 j := by
  have hstep : Primrec₂ fun (a : List ℕ+ × ℕ × List ℕ+ × List ℕ+) (iD : ℕ × ℕ) =>
      if iD.1 < a.2.2.2.length then
        recordDebtAt a.1 (a.2.2.2.getD iD.1 1) (a.2.2.1.getD (iD.1 + 1) 1)
      else iD.2 :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
      (primrec_recordDebtAt.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair ((Primrec.list_getD 1).comp
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.fst.comp Primrec.snd))
          ((Primrec.list_getD 1).comp
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))))
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_rec (Primrec.fst.comp Primrec.snd) hstep).of_eq fun a j =>
    (afterYesDebtAt_eq_rec _ _ _ _ j).symm

/-- Computability bookkeeping: the check of a list of records, read from a list of labels, is
primitive recursive: each of its conditions is a bounded check. -/
theorem primrec_isGoodRecordListAt :
    Primrec₂ fun (a : List ℕ+ × ℕ × ℕ × List ℕ+) (ms : List ℕ+) =>
      isGoodRecordListAt a.1 a.2.1 a.2.2.1 a.2.2.2 ms := by
  -- the planned displacements and debts, the debts read from the labels
  have hD : Primrec₂ fun (w : (List ℕ+ × ℕ × ℕ × List ℕ+) × List ℕ+) (j : ℕ) =>
      afterYesDisp w.1.2.1 w.1.2.2.2 w.2 j :=
    primrec_afterYesDisp.comp (Primrec.pair
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))) (Primrec.snd.comp Primrec.fst)))
      Primrec.snd
  have hδ : Primrec₂ fun (w : (List ℕ+ × ℕ × ℕ × List ℕ+) × List ℕ+) (j : ℕ) =>
      afterYesDebtAt w.1.1 w.1.2.2.1 w.1.2.2.2 w.2 j :=
    primrec_afterYesDebtAt.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.fst.comp Primrec.fst)))) (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))) (Primrec.snd.comp Primrec.fst))))
      Primrec.snd
  -- as many records as starts but one
  have hlen : Primrec fun w : (List ℕ+ × ℕ × ℕ × List ℕ+) × List ℕ+ =>
      decide (w.2.length + 1 = w.1.2.2.2.length) :=
    Primrec.eq.decide.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))
  -- each a jump record
  have hjump : Primrec fun w : (List ℕ+ × ℕ × ℕ × List ℕ+) × List ℕ+ =>
      w.2.all fun m => isJumpRecordAt w.1.1 m :=
    primrec_list_all Primrec.snd (primrec_isJumpRecordAt.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (primrec_pnat_val.comp Primrec.snd))
  -- each beyond the previous one
  have hlt : PrimrecRel fun (w : (List ℕ+ × ℕ × ℕ × List ℕ+) × List ℕ+) (i : ℕ) =>
      w.2.getD i 1 < w.2.getD (i + 1) 1 :=
    (Primrec.nat_lt.comp (primrec_pnat_val.comp ((Primrec.list_getD 1).comp
      (Primrec.snd.comp Primrec.fst) Primrec.snd)) (primrec_pnat_val.comp
        ((Primrec.list_getD 1).comp (Primrec.snd.comp Primrec.fst)
          (Primrec.succ.comp Primrec.snd)))).of_eq fun _ => PNat.coe_lt_coe _ _
  have horder : Primrec fun w : (List ℕ+ × ℕ × ℕ × List ℕ+) × List ℕ+ =>
      (List.range (w.2.length - 1)).all fun i => decide (w.2.getD i 1 < w.2.getD (i + 1) 1) :=
    primrec_list_all (Primrec.list_range.comp (Primrec.nat_sub.comp
      (Primrec.list_length.comp Primrec.snd) (Primrec.const 1))) hlt.decide
  -- the inequalities between the planned displacements and debts
  have hineq : PrimrecRel fun (w : (List ℕ+ × ℕ × ℕ × List ℕ+) × List ℕ+) (j : ℕ) =>
      afterYesDisp w.1.2.1 w.1.2.2.2 w.2 (j - 1) < afterYesDisp w.1.2.1 w.1.2.2.2 w.2 j ∧
        afterYesDebtAt w.1.1 w.1.2.2.1 w.1.2.2.2 w.2 (j - 1) ≤
          afterYesDebtAt w.1.1 w.1.2.2.1 w.1.2.2.2 w.2 j :=
    PrimrecPred.and
      (Primrec.nat_lt.comp (hD.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd
        (Primrec.const 1))) hD)
      (Primrec.nat_le.comp (hδ.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd
        (Primrec.const 1))) hδ)
  have hplan : Primrec fun w : (List ℕ+ × ℕ × ℕ × List ℕ+) × List ℕ+ =>
      (List.range' 1 w.2.length).all fun j =>
        decide (afterYesDisp w.1.2.1 w.1.2.2.2 w.2 (j - 1) < afterYesDisp w.1.2.1 w.1.2.2.2 w.2 j ∧
          afterYesDebtAt w.1.1 w.1.2.2.1 w.1.2.2.2 w.2 (j - 1) ≤
            afterYesDebtAt w.1.1 w.1.2.2.1 w.1.2.2.2 w.2 j) :=
    primrec_list_all (primrec_list_range'.comp (Primrec.const 1)
      (Primrec.list_length.comp Primrec.snd)) hineq.decide
  exact (Primrec.and.comp hlen (Primrec.and.comp hjump (Primrec.and.comp horder hplan))).of_eq
    fun _ => rfl

/-- Computability bookkeeping: the search within a list of labels is primitive recursive (the sixth
paragraph of the proof of Theorem 20: "the records by the search"): a bounded search over the cells
of the list, and over the finitely many lists that end at each. -/
theorem primrec_goodRecordListAt :
    Primrec fun a : List ℕ+ × ℕ × ℕ × List ℕ+ => goodRecordListAt a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  -- the lists of `k - 1` cells that end at the cell `i + 1`, and the check of each
  have hlists : Primrec₂ fun (a : List ℕ+ × ℕ × ℕ × List ℕ+) (i : ℕ) =>
      listsEndingAt (a.2.2.2.length - 1) i.succPNat :=
    primrec_listsEndingAt.comp (Primrec.nat_sub.comp (Primrec.list_length.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) (Primrec.const 1))
      (primrec_succPNat.comp Primrec.snd)
  have hany : Primrec₂ fun (a : List ℕ+ × ℕ × ℕ × List ℕ+) (i : ℕ) =>
      (listsEndingAt (a.2.2.2.length - 1) i.succPNat).any fun l =>
        isGoodRecordListAt a.1 a.2.1 a.2.2.1 a.2.2.2 l :=
    primrec_list_any hlists (primrec_isGoodRecordListAt.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd)
  -- the first cell at which some list passes the check
  have hn : Primrec fun a : List ℕ+ × ℕ × ℕ × List ℕ+ =>
      (List.range a.1.length).findIdx fun i =>
        (listsEndingAt (a.2.2.2.length - 1) i.succPNat).any fun l =>
          isGoodRecordListAt a.1 a.2.1 a.2.2.1 a.2.2.2 l :=
    Primrec.list_findIdx (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) hany
  -- the first list ending there that passes it
  have hfind : Primrec fun a : List ℕ+ × ℕ × ℕ × List ℕ+ =>
      (listsEndingAt (a.2.2.2.length - 1) ((List.range a.1.length).findIdx fun i =>
        (listsEndingAt (a.2.2.2.length - 1) i.succPNat).any fun l =>
          isGoodRecordListAt a.1 a.2.1 a.2.2.1 a.2.2.2 l).succPNat).find? fun l =>
        isGoodRecordListAt a.1 a.2.1 a.2.2.1 a.2.2.2 l :=
    primrec_list_find? (hlists.comp Primrec.id hn) primrec_isGoodRecordListAt
  exact (Primrec.ite (Primrec.nat_lt.comp (Primrec.list_length.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 2))
    (Primrec.const (some []))
    (Primrec.ite (Primrec.nat_lt.comp hn (Primrec.list_length.comp Primrec.fst)) hfind
      (Primrec.const none))).of_eq fun _ => rfl

/-- Computability bookkeeping: the moves of the walk through a plan, with the bounded search for the
interval, are primitive recursive, as the integers `±1`, when the planned displacements and debts
are. -/
theorem primrec_planMoveWithin {α : Type} [Primcodable α] {pD pδ : α → ℕ → ℕ}
    (hD : Primrec₂ pD) (hδ : Primrec₂ pδ) :
    Primrec₂ fun (a : α) (t : ℕ) => ((planMoveWithin (pD a) (pδ a) t : ℤˣ) : ℤ) := by
  have hT : Primrec fun q : ℕ × (α × ℕ) => planTime (pD q.2.1) (pδ q.2.1) (q.1 - 1) :=
    Primrec.nat_add.comp (hD.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)))
      (hδ.comp (Primrec.fst.comp Primrec.snd) (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)))
  have hcond : PrimrecRel fun (y : ℕ) (x : α × ℕ) => planTime (pD x.1) (pδ x.1) (y - 1) < x.2 ∧
      x.2 ≤ planTime (pD x.1) (pδ x.1) (y - 1) + (pδ x.1 y - pδ x.1 (y - 1)) ∧
      (x.2 - planTime (pD x.1) (pδ x.1) (y - 1)) % 2 = 0 :=
    PrimrecPred.and (Primrec.nat_lt.comp hT (Primrec.snd.comp Primrec.snd))
      (PrimrecPred.and (Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (Primrec.nat_add.comp hT
        (Primrec.nat_sub.comp (hδ.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
          (hδ.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.nat_sub.comp Primrec.fst (Primrec.const 1))))))
        (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp
          (Primrec.snd.comp Primrec.snd) hT) (Primrec.const 2)) (Primrec.const 0)))
  refine (Primrec.ite ((PrimrecRel.exists_mem_list hcond).comp
    (primrec_list_range'.comp (Primrec.const 1) Primrec.snd) Primrec.id) (Primrec.const (-1 : ℤ))
    (Primrec.const 1)).of_eq fun x => ?_
  dsimp only [id]
  rw [planMoveWithin]
  by_cases h : ∃ y ∈ List.range' 1 x.2, planTime (pD x.1) (pδ x.1) (y - 1) < x.2 ∧
      x.2 ≤ planTime (pD x.1) (pδ x.1) (y - 1) + (pδ x.1 y - pδ x.1 (y - 1)) ∧
      (x.2 - planTime (pD x.1) (pδ x.1) (y - 1)) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
    simp
  · rw [ite_eq_right h, ite_eq_right h]
    simp

/-- Computability bookkeeping: the moves of the strategy of Theorem 20, read from a list of labels
with a plan, are primitive recursive, as the integers `±1` (the sixth paragraph of its proof: "the
walk's moves from the records and their heights"); `true ∈ h` is the test
`h.idxOf true < h.length`. -/
theorem primrec_adaptOnceMoveAt :
    Primrec₂ fun (x : List ℕ+ × List Bool × (ℕ × ℕ × List ℕ+ × List ℕ+)) (s : ℕ) =>
      ((adaptOnceMoveAt x.1 x.2.1 x.2.2 s : ℤˣ) : ℤ) := by
  -- after the first "Yes": the walk through the plan, its debts read from the labels
  have hplan : Primrec₂ fun (x : List ℕ+ × List Bool × (ℕ × ℕ × List ℕ+ × List ℕ+)) (s : ℕ) =>
      ((planMoveWithin (afterYesDisp x.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
        (afterYesDebtAt x.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) s : ℤˣ) : ℤ) :=
    primrec_planMoveWithin
      (primrec_afterYesDisp.comp (Primrec.pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
        Primrec.snd)
      (primrec_afterYesDebtAt.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd)
  -- whether the time is after the first "Yes" of `h`
  have hidx : Primrec fun q : (List ℕ+ × List Bool × (ℕ × ℕ × List ℕ+ × List ℕ+)) × ℕ =>
      q.1.2.1.idxOf true :=
    Primrec.list_idxOf.comp (Primrec.const true) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hafter : PrimrecPred fun q : (List ℕ+ × List Bool × (ℕ × ℕ × List ℕ+ × List ℕ+)) × ℕ =>
      true ∈ q.1.2.1 ∧ q.1.2.1.idxOf true + 1 < q.2 :=
    PrimrecPred.and ((Primrec.nat_lt.comp hidx (Primrec.list_length.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).of_eq fun _ =>
        List.idxOf_lt_length_iff)
      (Primrec.nat_lt.comp (Primrec.succ.comp hidx) Primrec.snd)
  refine (Primrec.ite hafter hplan (primrec_preYesMove.comp (Primrec.fst.comp Primrec.fst)
    Primrec.snd)).of_eq fun q => ?_
  dsimp only
  rw [adaptOnceMoveAt]
  by_cases h : true ∈ q.1.2.1 ∧ q.1.2.1.idxOf true + 1 < q.2
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The displacement as a recursion on the time, the form that `Primrec.nat_rec` computes. -/
theorem displacement_eq_rec (d : ℕ → ℤˣ) (t : ℕ) :
    displacement d t = t.rec (motive := fun _ => ℤ) 0 fun s D => D + (d (s + 1) : ℤ) := by
  induction t with
  | zero => exact displacement_zero d
  | succ t ih => rw [displacement_succ, ih]

/-- Computability bookkeeping: the displacements of primitive recursive moves are primitive
recursive. -/
theorem primrec_displacement {α : Type} [Primcodable α] {d : α → ℕ → ℤˣ}
    (hd : Primrec₂ fun a s => ((d a s : ℤˣ) : ℤ)) :
    Primrec₂ fun a t => displacement (d a) t := by
  have hstep : Primrec₂ fun (a : α) (sD : ℕ × ℤ) => sD.2 + ((d a (sD.1 + 1) : ℤˣ) : ℤ) :=
    primrec_int_add.comp (Primrec.snd.comp Primrec.snd)
      (hd.comp Primrec.fst (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.nat_rec (Primrec.const 0) hstep).of_eq fun a t =>
    (displacement_eq_rec (d a) t).symm

/-- Lemma 17's input along a history, read from a list of labels with a plan, as one list of
pairs, the form that `Primrec.list_map` computes. -/
theorem guessInputAt_eq_map (ℓ : List ℕ+) (h : List Bool) (p : ℕ × ℕ × List ℕ+ × List ℕ+) :
    guessInputAt ℓ h p = (List.range h.length).map fun r =>
      (displacement (adaptOnceMoveAt ℓ h p) (r + 1), h.getD r false) := by
  unfold guessInputAt
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  have hi : i < h.length := by simpa using hi₂
  simp [List.getElem_zip, List.getElem?_eq_getElem hi]

/-- Computability bookkeeping: Lemma 17's input along a history, read from a list of labels with a
plan, is primitive recursive. -/
theorem primrec_guessInputAt :
    Primrec fun x : List ℕ+ × List Bool × (ℕ × ℕ × List ℕ+ × List ℕ+) =>
      guessInputAt x.1 x.2.1 x.2.2 := by
  have hentry : Primrec₂ fun (x : List ℕ+ × List Bool × (ℕ × ℕ × List ℕ+ × List ℕ+)) (r : ℕ) =>
      (displacement (adaptOnceMoveAt x.1 x.2.1 x.2.2) (r + 1), x.2.1.getD r false) :=
    Primrec.pair ((primrec_displacement primrec_adaptOnceMoveAt).comp Primrec.fst
      (Primrec.succ.comp Primrec.snd))
      ((Primrec.list_getD false).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd)
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp
    (Primrec.fst.comp Primrec.snd))) hentry).of_eq fun x => (guessInputAt_eq_map _ _ _).symm

/-- Computability bookkeeping: `singletonOf` is primitive recursive. -/
theorem primrec_singletonOf : Primrec singletonOf := by
  have hl : Primrec₂ fun (_ : Option (List ℕ+)) (l : List ℕ+) =>
      if l.length = 1 then l.head? else none :=
    Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1))
      (Primrec.list_head?.comp Primrec.snd) (Primrec.const none)
  exact (Primrec.option_bind Primrec.id hl).of_eq fun _ => rfl

/-- The action of the algorithm of Theorem 20 as a value that a program can output
(`Action.code`): the move `d_{t+1}` as an integer, or the guess `z + D_t`, read as
a cell through `toNat` and `toPNat'`, exact when `z + D_t ≥ 1`, as when `v` is
Lemma 17's answer on its input along `h`. -/
theorem code_adaptOnceActionAt (ℓ : List ℕ+) (h : List Bool) (p : ℕ × ℕ × List ℕ+ × List ℕ+)
    (v : Option (List ℕ+)) :
    Action.code (adaptOnceActionAt ℓ h p v) = (singletonOf v).elim
      (.inl (adaptOnceMoveAt ℓ h p (h.length + 1) : ℤ)) fun z =>
        .inr (((z : ℤ) + displacement (adaptOnceMoveAt ℓ h p) h.length).toNat.toPNat') := by
  unfold adaptOnceActionAt
  cases singletonOf v <;> rfl

/-- Computability bookkeeping: the action of the algorithm of Theorem 20, through `Action.code`, is
primitive recursive in the labels, the history, the plan and Lemma 17's answer on the history (the
sixth paragraph of its proof: "the guesses are computed by Lemma 17"). -/
theorem primrec_code_adaptOnceActionAt :
    Primrec₂ fun (x : List ℕ+ × List Bool × (ℕ × ℕ × List ℕ+ × List ℕ+))
      (v : Option (List ℕ+)) => Action.code (adaptOnceActionAt x.1 x.2.1 x.2.2 v) := by
  have hmove : Primrec fun q : (List ℕ+ × List Bool × (ℕ × ℕ × List ℕ+ × List ℕ+)) ×
      Option (List ℕ+) => (Sum.inl ((adaptOnceMoveAt q.1.1 q.1.2.1 q.1.2.2 (q.1.2.1.length + 1)
        : ℤˣ) : ℤ) : ℤ ⊕ ℕ+) :=
    Primrec.sumInl.comp (primrec_adaptOnceMoveAt.comp Primrec.fst (Primrec.succ.comp
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))))
  have hguess : Primrec₂ fun (q : (List ℕ+ × List Bool × (ℕ × ℕ × List ℕ+ × List ℕ+)) ×
      Option (List ℕ+)) (z : ℕ+) => (Sum.inr (((z : ℤ) +
        displacement (adaptOnceMoveAt q.1.1 q.1.2.1 q.1.2.2) q.1.2.1.length).toNat.toPNat') :
          ℤ ⊕ ℕ+) :=
    Primrec.sumInr.comp (primrec_toPNat'.comp (primrec_add_int_toNat.comp
      (primrec_pnat_val.comp Primrec.snd) ((primrec_displacement primrec_adaptOnceMoveAt).comp
        (Primrec.fst.comp Primrec.fst) (Primrec.list_length.comp
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
  exact (Primrec.option_casesOn (primrec_singletonOf.comp Primrec.snd) hmove hguess).of_eq
    fun q => by
      dsimp only
      rw [code_adaptOnceActionAt]
      cases singletonOf q.2 <;> rfl

/-- Computability bookkeeping: the plan after a first "Yes", read from a list of labels, is
computable when `G` is (the sixth paragraph of the proof of Theorem 20: "After it, `S_τ` and the
guesses are computed by Lemma 17, the records by the search"): `G` runs on the initial segments of
the list (`computable_answerWithin`), and the walk before the first "Yes" and the search are
primitive recursive. -/
theorem computable_afterYesPlanAt {G : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))}
    (hG : Computable₂ G) : Computable₂ (afterYesPlanAt G) := by
  -- `D_τ` and the debt `δ = τ - D_τ`, read from the labels
  have hDτ : Primrec fun x : ℕ × List ℕ+ => (preYesDispAt x.2 x.1).toNat :=
    primrec_int_toNat.comp (primrec_preYesDispAt.comp Primrec.snd Primrec.fst)
  have hδ : Primrec fun x : ℕ × List ℕ+ => ((x.1 : ℤ) - preYesDispAt x.2 x.1).toNat :=
    primrec_sub_int_toNat.comp Primrec.fst (primrec_preYesDispAt.comp Primrec.snd Primrec.fst)
  -- the search, given `G`'s answer `v`
  have hsearch : Primrec₂ fun (x : ℕ × List ℕ+) (v : Option (List ℕ+)) =>
      (goodRecordListAt x.2 (preYesDispAt x.2 x.1).toNat ((x.1 : ℤ) - preYesDispAt x.2 x.1).toNat
        (v.getD [])).map fun ms =>
          ((preYesDispAt x.2 x.1).toNat, ((x.1 : ℤ) - preYesDispAt x.2 x.1).toNat, v.getD [], ms) :=
    Primrec.option_map (primrec_goodRecordListAt.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
      (Primrec.pair (hDτ.comp Primrec.fst) (Primrec.pair (hδ.comp Primrec.fst)
        (Primrec.option_getD.comp Primrec.snd (Primrec.const []))))))
      (Primrec.pair (hDτ.comp (Primrec.fst.comp Primrec.fst)) (Primrec.pair
        (hδ.comp (Primrec.fst.comp Primrec.fst)) (Primrec.pair
          (Primrec.option_getD.comp (Primrec.snd.comp Primrec.fst) (Primrec.const []))
          Primrec.snd)))
  -- Lemma 17's answer for `S_τ`, from `G` run on the initial segments of the labels
  have hans : Computable fun x : ℕ × List ℕ+ =>
      answerWithin G (firstYesInput (preYesDisps (labelReports x.2) x.1) x.1) x.2 :=
    (computable_answerWithin hG).comp (primrec_firstYesInput.comp
      (primrec_preYesDisps.comp Primrec.snd Primrec.fst) Primrec.fst).to_comp Computable.snd
  exact (Computable.option_bind hans hsearch.to_comp).of_eq fun _ => rfl

/-- Computability bookkeeping: the algorithm of the proof of Theorem 20 is computable for every
computable `G`, as the theorem's "There is an algorithm" says. The proof does not write this. "Each
action is computed from finitely many labels", and each step that the proof describes is a
primitive recursive operation on finite lists or runs `G` on the initial segments of the labels
(`computable_answerWithin`): the moves before the first "Yes" (`primrec_preYesMove`), the plan
after it (`computable_afterYesPlanAt`), with the search (`primrec_goodRecordListAt`), the walk's
moves (`primrec_adaptOnceMoveAt`) and the action (`primrec_code_adaptOnceActionAt`); Mathlib's
combinators compose them. -/
theorem computable_adaptOnceRule {G : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))}
    (hG : Computable₂ G) : Computable₂ fun h ℓ => (adaptOnceRule G h ℓ).map Action.code := by
  -- the plan after the first "Yes" of `h`, or the placeholder
  have hidx : Primrec fun x : List Bool × List ℕ+ => x.1.idxOf true :=
    Primrec.list_idxOf.comp (Primrec.const true) Primrec.fst
  have hplan : Computable fun x : List Bool × List ℕ+ =>
      if true ∈ x.1 then afterYesPlanAt G (x.1.idxOf true + 1) x.2 else some (0, 0, [], []) :=
    computable_ite ((Primrec.nat_lt.comp hidx (Primrec.list_length.comp Primrec.fst)).of_eq
      fun _ => List.idxOf_lt_length_iff)
      ((computable_afterYesPlanAt hG).comp (Primrec.succ.comp hidx).to_comp Computable.snd)
      (Computable.const _)
  -- Lemma 17's answer on the input along `h`, and the action's code
  have hinput : Primrec fun y : (List Bool × List ℕ+) × (ℕ × ℕ × List ℕ+ × List ℕ+) =>
      guessInputAt y.1.2 y.1.1 y.2 :=
    primrec_guessInputAt.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
      (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hcode : Primrec₂ fun (y : (List Bool × List ℕ+) × (ℕ × ℕ × List ℕ+ × List ℕ+))
      (v : Option (List ℕ+)) => Action.code (adaptOnceActionAt y.1.2 y.1.1 y.2 v) :=
    primrec_code_adaptOnceActionAt.comp (Primrec.pair
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst))) Primrec.snd
  have hact : Computable₂ fun (x : List Bool × List ℕ+) (p : ℕ × ℕ × List ℕ+ × List ℕ+) =>
      (answerWithin G (guessInputAt x.2 x.1 p) x.2).map fun v =>
        Action.code (adaptOnceActionAt x.2 x.1 p v) :=
    Computable.option_map ((computable_answerWithin hG).comp hinput.to_comp
      (Computable.snd.comp Computable.fst)) hcode.to_comp
  -- the list must hold the labels of the first `3(t + 1)` cells
  have hlen : PrimrecPred fun x : List Bool × List ℕ+ => 3 * (x.1.length + 1) ≤ x.2.length :=
    Primrec.nat_le.comp (Primrec.nat_mul.comp (Primrec.const 3)
      (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)))
      (Primrec.list_length.comp Primrec.snd)
  refine (computable_ite hlen (Computable.option_bind hplan hact) (Computable.const none)).of_eq
    fun x => ?_
  dsimp only
  rw [adaptOnceRule]
  by_cases h3 : 3 * (x.1.length + 1) ≤ x.2.length
  · rw [ite_eq_left h3, ite_eq_left h3, Option.map_bind]
    simp only [Function.comp_def, Option.map_map]
  · rw [ite_eq_right h3, ite_eq_right h3]
    rfl

/-! ## Theorem 20: adapting once is enough -/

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

Proof, as in the paper. Before the first "Yes" the algorithm takes the debts `δ = 0, 2, 4, …` in
turn: at each it marches until every start `z ≤ δ - 1` would have reported "Yes" at some read so
far, and then it steps left (`preYesDisps`, `preYesMove`). Whether a start reports "Yes" is read
from the labels (`labelReports`, `preYesMove_labels`); each march ends (`preYes_march_ends`), since
infinitely many cells have `c(n) ≤ n` (`infinitely_many_low_labels`); and the displacement never
becomes negative (`preYes_displacement_nonneg`). Every debt is reached (`preYes_debt_unbounded`),
so the trolley's start reports "Yes" (`exists_first_yes`), first at the time `τ` (`firstYesTime`),
at a debt `δ ≥ 2` (`two_le_debt_first_yes`, which the formal proof does not need, since
`preYes_ruled_out` holds at every debt); Bob does not guess before, since `S_t` is infinite
(`not_singleton_of_no_yes`, a step that the text does not write). The starts `z ≤ δ - 3` have left
(`preYes_ruled_out`), so `S_τ` consists of starts `z ≥ δ - 2` and is finite by clock finiteness
(`consistentStarts_first_yes_ge`), and Lemma 17 computes it as `y_1 < ⋯ < y_k` (`firstYesStarts`,
`answer_firstYesInput`). After the first "Yes" the search checks the lists of records that end at
the cells `n = 1, 2, …` in turn (`listsEndingAt`, `goodRecordList`), and it ends, since such lists
exist (`exists_jumpRecords_spread`, `exists_goodRecordList`, `afterYesRecords_spec`). The walk goes
through the plan of the starts and the records (`afterYesPlanDisp`, `afterYesPlanDebt`,
`adaptOnceWalk`): as in the proof of Lemma 9(ii)–(iv), it is at the displacement `D̂_i` at the time
`T_i` and never drops below `D_τ` (`isPlan_afterYes`, `planTime_afterYes_zero`,
`displacement_adaptOnceWalk`). `T_i` is `c(m_i)` or `c(m_i) - 1` (`afterYes_time`), so Lemma 7
applies at `T_i` (`afterYes_observation`), and by the time `T_k` only the trolley's start is left,
the times `T_i` increasing (`afterYes_rivals_eliminated`, a step that the text does not write). So
the trolley never reaches the cliff, the play goes on until `S_t` is a singleton, and Bob guesses
right (`adaptOnce_winsOn_of_singleton`, `adaptOnce_wins`; a step that the text does not write, which
the proof of Theorem 10 writes). The algorithm (`adaptOnceRule`), run with an algorithm that
Lemma 17 provides (`exists_isGuessAlgorithm`), computes this strategy (`answer_adaptOnceRule`) and
is computable (`computable_adaptOnceRule`). The strategy's moves (`adaptOnceMoves`) are the walk
fixed in advance (`preYesMove`) until the first "Yes", and the walk for the time `τ` of that report
(`adaptOnceWalk`) after it, as the theorem states.
-/
theorem adapting_once_is_enough :
    ∃ R : List Bool → List ℕ+ → Option Action,
      (Computable₂ fun h ℓ => (R h ℓ).map Action.code) ∧
      ∀ c : Equiv.Perm ℕ+, ¬ HasIdentityTail c →
        ∃ σ : Strategy, (∀ h, answer R c h = some (σ h)) ∧ (∀ x : ℕ+, WinsOn c σ x) ∧
          (∃ d : ℕ → ℤˣ, ∀ h, true ∉ h → σ h = .move (d (h.length + 1)) ∨ ∃ g, σ h = .guess g) ∧
          ∃ e : ℕ → ℕ → ℤˣ, ∀ h, true ∈ h →
            σ h = .move (e (h.idxOf true + 1) (h.length + 1)) ∨ ∃ g, σ h = .guess g := by
  -- Lemma 17 gives an algorithm `G` with the property of its statement
  obtain ⟨G, hGc, hG⟩ := exists_isGuessAlgorithm
  refine ⟨adaptOnceRule G, computable_adaptOnceRule hGc, fun c hc => ?_⟩
  -- at each history the strategy guesses, or makes the move `d_{t+1}` of `adaptOnceMoves`
  have hact : ∀ h, adaptOnce c h = .move (adaptOnceMoves c h (h.length + 1)) ∨
      ∃ g, adaptOnce c h = .guess g := fun h => by
    dsimp only [adaptOnce]
    by_cases hS : ∃ z, consistentStartsOfHistory c (displacement (adaptOnceMoves c h)) h = {z}
    · rw [dite_eq_left hS]
      exact Or.inr ⟨_, rfl⟩
    · rw [dite_eq_right hS]
      exact Or.inl rfl
  refine ⟨adaptOnce c, answer_adaptOnceRule hG hc, adaptOnce_wins c hc,
    ⟨preYesMove (report c), fun h hh => ?_⟩, adaptOnceWalk c, fun h hh => ?_⟩
  · -- before the first "Yes", the walk fixed in advance
    rcases hact h with hm | hg
    · rw [hm, adaptOnceMoves, ite_eq_right hh]
      exact Or.inl rfl
    · exact Or.inr hg
  · -- after it, the walk for the time `τ = h.idxOf true + 1` of the first "Yes"
    rcases hact h with hm | hg
    · rw [hm, adaptOnceMoves, ite_eq_left hh]
      exact Or.inl rfl
    · exact Or.inr hg

end TrolleyRetrieval
