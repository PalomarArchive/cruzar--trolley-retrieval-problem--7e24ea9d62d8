/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib
public import TrolleyRetrieval.Losing
public import TrolleyRetrieval.JumpRecords

/-!
# Section 6 of the paper: record chains and the record walk

Lemma 9 (`recordWalk_records`, `walkAlong_phases`, `walkAlong_times`, `walkAlong_displacement`),
equation (2) (`observation_split`), Theorem 10 (`walks_along_record_chains_win`) and the Dichotomy
Theorem (`dichotomy_theorem`), compared, with the Challenge's statements. Definition 8 (the record
chains and the walk along one: `chainCell`, `chainDisp`, `chainDebt`, `chainTime`, `IsRecordChain`,
`chainMove`, `walkAlong`; the record walk: `recordCell`, `recordWalk`) and observation `y`
(`observationReport`) are the Challenge's definitions, copied in `TrolleyRetrieval.Definitions`.
Lemma 9(i) and Theorem 10 assume that `c` has no identity tail; Lemma 9(ii)–(iv) and equation (2)
are about any record chain; and the Dichotomy Theorem holds for every `c`.

* Lemma 9(i), the record walk's records: among the jump records `≥ m_{y-1} + 2` a least height
  exists and is attained (`exists_isJumpRecord_least_height`, by Lemma 6), and the record `m_y` is
  the first record attaining it (`recordCell_succ_spec`); heights that never decrease give debts
  that never decrease (`chainDebt_le_of_height_le`), so the records, read as cells
  (`chainCell_recordCell`), form a record chain.
* Lemma 9(ii) and (iii), for any record chain: `m_y ≥ 2y` (`two_mul_le_chainCell`), the two phases,
  and the observation times.
* Lemma 9(iv), for any *plan*: planned displacements and debts with the properties that Lemma 9(ii)
  proves for a record chain (`IsPlan`), the times `planTime` and the moves `planMove`.
  Every time after the plan's start lies in one interval `T_{y-1} < t ≤ T_y`
  (`exists_mem_interval`, `eq_of_mem_interval`), whose moves are a hover and a march
  (`planMove_interval`, `displacement_planMove_interval`); so the displacement never drops below
  its value at the start, and at the time `T_y` it exceeds that value by `pD y - pD 0`
  (`displacement_planMove`): a walk at `pD 0` at the start reaches the planned displacements.
  A record chain gives a plan (`isPlan_chain`), which starts at `D̂_0 = 0` at the time `T_0 = 0`,
  and the walk along it is the walk through that plan (`chainMove_eq_planMove`).
* Theorem 10: the walk's consistent-start set (`walkAlongStarts`) and the bridge to Section 4
  (`walkAlong_consistentStarts`); the play goes on until `S_t` is a singleton
  (`walkAlong_winsOn_of_singleton`), the trolley reports "Yes" at observation `x^* + 1`
  (`walkAlong_reports_yes`), and the rivals are eliminated (`walkAlong_rivals_eliminated`). Its last
  conjunct is the definition of a fixed walk (`isFixedWalk_iff`), and the record walk is a winning
  fixed walk (`recordWalk_isFixedWalk_and_wins`).
* The Dichotomy Theorem: Theorems 1 and 10.
-/

@[expose] public section

namespace TrolleyRetrieval

/-! ## Definition 8: the values of a sequence -/

/-- `m_y` for a start `y` (Definition 8): `chainCell` reads the sequence at `y`. -/
theorem chainCell_coe (m : ℕ+ → ℕ+) (y : ℕ+) : chainCell m y = m y := by
  rw [chainCell, ite_eq_right y.ne_zero, PNat.coe_toPNat']

/-- `δ̂_y = 2⌊(a_y + y)/2⌋` for `y ≥ 1` (Definition 8). Division in `ℕ` rounds down; `toNat` is
exact when `m_y` is a jump record, whose height is positive (Lemma 6). -/
theorem chainDebt_of_ne_zero (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) {y : ℕ} (hy : y ≠ 0) :
    chainDebt c m y = 2 * ((height c (m y.toPNat') + y).toNat / 2) := by
  rw [chainDebt, ite_eq_right hy]

/-- `T_0 = 0` (Definition 8). -/
theorem chainTime_zero (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) : chainTime c m 0 = 0 := by
  simp [chainTime, chainDisp, chainDebt, chainCell]

/-! ## Lemma 9 (i): the record walk's records -/

/-- The first step of the proof of Lemma 9(i): if `c` has no identity tail, then, for every `n`,
the jump records `m ≥ n` have a least height, attained by one of them. By Lemma 6 the jump records
form an infinite set, so some of them are `≥ n`, and their heights are positive integers. -/
theorem exists_isJumpRecord_least_height (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c)
    (n : ℕ) :
    ∃ k : ℕ+, IsJumpRecord c k ∧ n ≤ (k : ℕ) ∧
      ∀ k' : ℕ+, IsJumpRecord c k' → n ≤ (k' : ℕ) → height c k ≤ height c k' := by
  classical
  -- the jump records form an infinite set (Lemma 6), so some of them are `≥ n`
  have hex : ∃ k : ℕ+, IsJumpRecord c k ∧ n ≤ (k : ℕ) := by
    by_contra hno
    simp only [not_exists, not_and, not_le] at hno
    apply (jump_records c).2 hc
    refine (Set.Finite.preimage (f := ((↑) : ℕ+ → ℕ))
      (fun a _ b _ hab => PNat.coe_injective hab) (Set.finite_lt_nat n)).subset fun k hk => ?_
    exact hno k hk
  -- their heights are positive integers (Lemma 6), so a least height exists and is attained
  obtain ⟨a, ⟨k, hk, hnk, rfl⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun a => ∃ k : ℕ+, IsJumpRecord c k ∧ n ≤ (k : ℕ) ∧ height c k = a)
    ⟨0, fun a ⟨k, hk, _, ha⟩ => ha ▸ ((jump_records c).1 k hk).le⟩
    (by obtain ⟨k, hk, hnk⟩ := hex; exact ⟨_, k, hk, hnk, rfl⟩)
  exact ⟨k, hk, hnk, fun k' hk' hnk' => hmin _ ⟨k', hk', hnk', rfl⟩⟩

/-- The record `m_{y+1}` of Definition 8 exists, for `c` without an identity tail (the first
sentence of the proof of Lemma 9(i)): it is a jump record `≥ m_y + 2` of least height among the jump
records `≥ m_y + 2`, and every one of these that comes before it is higher, so it is the first
record attaining the least height. `recordCell` takes `m_{y+1}` as the least element (`sInf`) of the
set of the jump records `≥ m_y + 2` of least height; that set is non-empty
(`exists_isJumpRecord_least_height`), so its least element lies in it. -/
theorem recordCell_succ_spec (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) (y : ℕ) :
    ∃ k : ℕ+, (k : ℕ) = recordCell c (y + 1) ∧ IsJumpRecord c k ∧
      recordCell c y + 2 ≤ (k : ℕ) ∧
      ∀ k' : ℕ+, IsJumpRecord c k' → recordCell c y + 2 ≤ (k' : ℕ) →
        height c k ≤ height c k' ∧ (k' < k → height c k < height c k') := by
  -- the jump records `≥ m_y + 2` of least height form a non-empty set
  set A : Set ℕ := {m | ∃ k : ℕ+, (k : ℕ) = m ∧ IsJumpRecord c k ∧ recordCell c y + 2 ≤ m ∧
      ∀ k' : ℕ+, IsJumpRecord c k' → recordCell c y + 2 ≤ (k' : ℕ) → height c k ≤ height c k'}
    with hA
  have hrec : recordCell c (y + 1) = sInf A := rfl
  obtain ⟨k₀, hk₀, hnk₀, hmin₀⟩ := exists_isJumpRecord_least_height c hc (recordCell c y + 2)
  have hne : A.Nonempty := ⟨k₀, k₀, rfl, hk₀, hnk₀, hmin₀⟩
  -- so `m_{y+1}`, its least element, lies in it
  obtain ⟨k, hkm, hk, hnk, hmin⟩ := Nat.sInf_mem hne
  rw [← hrec] at hkm hnk
  refine ⟨k, hkm, hk, by omega, fun k' hk' hnk' => ⟨hmin k' hk' hnk', fun hlt => ?_⟩⟩
  -- a jump record before it with the same least height would lie in the set too
  refine lt_of_le_of_ne (hmin k' hk' hnk') fun heq => ?_
  have hle : sInf A ≤ (k' : ℕ) :=
    Nat.sInf_le ⟨k', rfl, hk', hnk', fun k'' hk'' hnk'' => heq ▸ hmin k'' hk'' hnk''⟩
  have hlt' := (PNat.coe_lt_coe _ _).mpr hlt
  omega

/-- The record walk's records, read as cells, are its sequence `m_1, m_2, …` (Definition 8), for `c`
without an identity tail: the sequence `y ↦ (recordCell c y).toPNat'` has `m_y = recordCell c y` for
every `y`, `m_0 = 0` included, since `m_y ≥ m_{y-1} + 2 ≥ 2` for `y ≥ 1`
(`recordCell_succ_spec`), so `toPNat'` is exact. -/
theorem chainCell_recordCell (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) (y : ℕ) :
    chainCell (fun y => (recordCell c y).toPNat') y = recordCell c y := by
  rcases y with _ | y
  · simp [chainCell, recordCell]
  · obtain ⟨k, hkm, -, -, -⟩ := recordCell_succ_spec c hc y
    have hpos : 0 < recordCell c (y + 1) := hkm ▸ k.pos
    show (if y + 1 = 0 then 0 else ((recordCell c ((y + 1).toPNat' : ℕ)).toPNat' : ℕ)) = _
    rw [ite_eq_right (show y + 1 ≠ 0 by omega), PNat.toPNat'_coe (show 0 < y + 1 by omega),
      PNat.toPNat'_coe hpos]

/-- The last step of the proof of Lemma 9(i), which the proof of Proposition 19 reuses: heights that
never decrease give debts that never decrease. Put `a_0 := 0`, and let `0 ≤ a_1` and
`a_y ≤ a_{y+1}` for `y ≥ 1`. Then, for every `y ≥ 1`, `a_y + y > a_{y-1} + (y - 1)`; the debts
`δ̂_y` and `δ̂_{y-1}` are these two numbers rounded down to even integers (`δ̂_0 = 0` is `a_0 + 0`
rounded down), and rounding down never reverses an order, so `δ̂_y ≥ δ̂_{y-1}`. -/
theorem chainDebt_le_of_height_le (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (h0 : 0 ≤ height c (m 1))
    (hle : ∀ y, 1 ≤ y → height c (m y.toPNat') ≤ height c (m (y + 1).toPNat')) (y : ℕ)
    (hy : 1 ≤ y) : chainDebt c m (y - 1) ≤ chainDebt c m y := by
  -- with `a_0 := 0`, the height `a_{y-1}` is at most `a_y`, and `δ̂_{y-1}` is `a_{y-1} + (y - 1)`
  -- rounded down to an even integer
  obtain ⟨a, ha, hδ⟩ : ∃ a : ℤ, a ≤ height c (m y.toPNat') ∧
      chainDebt c m (y - 1) = 2 * ((a + ((y - 1 : ℕ) : ℤ)).toNat / 2) := by
    rcases Nat.lt_or_ge y 2 with h | h
    · obtain rfl : y = 1 := by omega
      exact ⟨0, h0, by simp [chainDebt]⟩
    · refine ⟨height c (m (y - 1).toPNat'), ?_, chainDebt_of_ne_zero c m (by omega)⟩
      have := hle (y - 1) (by omega)
      rwa [Nat.sub_add_cancel (show 1 ≤ y by omega)] at this
  -- so `a_y + y > a_{y-1} + (y - 1)`, and rounding down to even integers never reverses an order
  rw [hδ, chainDebt_of_ne_zero c m (show y ≠ 0 by omega)]
  omega

/-- **Lemma 9 (i)**

> For every $y\ge1$, (i) applies to the record walk, while (ii)–(iv) apply to the walk along any
> record chain: … the record $m_y$ exists, $m_y\ge m_{y-1}+2$, and $1\le a_1\le a_2\le\cdots$; in
> particular, the sequence $m_1,m_2,\dots$ is a record chain;

Formal reading: for `c` without an identity tail, the record walk's records `m_y = recordCell c y`,
for every `y ≥ 1`: `m_y` is a cell `k` that is a jump record of least height among the jump records
`≥ m_{y-1} + 2`, and every such jump record before `k` is higher, so `k` is the first one of least
height; `m_y ≥ m_{y-1} + 2`; and `1 ≤ a_y ≤ a_{y+1}`. Last, the sequence, read as cells, is a record
chain.

Proof, as in the paper: by Lemma 6 the jump records `m ≥ m_{y-1} + 2` form an infinite set, and
their heights are positive integers, so a least height exists and is attained
(`exists_isJumpRecord_least_height`), and `m_y` is the first record attaining it
(`recordCell_succ_spec`). The sets over which these least heights are taken shrink as `y` grows, so
the least heights can only grow: `a_y ≤ a_{y+1}`. Then, with `a_0 := 0`, heights that never decrease
give debts that never decrease (`chainDebt_le_of_height_le`): the records, read as cells
(`chainCell_recordCell`), form a record chain.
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
  -- for every `y ≥ 1`: the record `m_y` exists, `m_y ≥ m_{y-1} + 2`, and `1 ≤ a_y ≤ a_{y+1}`
  have hrec : ∀ y, 1 ≤ y →
      (∃ k : ℕ+, (k : ℕ) = recordCell c y ∧ IsJumpRecord c k ∧
        ∀ k' : ℕ+, IsJumpRecord c k' → recordCell c (y - 1) + 2 ≤ (k' : ℕ) →
          height c k ≤ height c k' ∧ (k' < k → height c k < height c k')) ∧
      recordCell c (y - 1) + 2 ≤ recordCell c y ∧
      1 ≤ height c (recordCell c y).toPNat' ∧
      height c (recordCell c y).toPNat' ≤ height c (recordCell c (y + 1)).toPNat' := by
    intro y hy
    obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    -- the record `m_{y+1}` exists: the first jump record of least height among those `≥ m_y + 2`
    obtain ⟨k, hkm, hk, hnk, hmin⟩ := recordCell_succ_spec c hc y
    have hkk : (recordCell c (y + 1)).toPNat' = k := by rw [← hkm, PNat.coe_toPNat']
    -- the next record, `m_{y+2}`, is a jump record `≥ m_{y+1} + 2`, so `≥ m_y + 2`
    obtain ⟨k₂, hkm₂, hk₂, hnk₂, -⟩ := recordCell_succ_spec c hc (y + 1)
    have hkk₂ : (recordCell c (y + 1 + 1)).toPNat' = k₂ := by rw [← hkm₂, PNat.coe_toPNat']
    refine ⟨⟨k, hkm, hk, hmin⟩, by omega, ?_, ?_⟩
    · -- `a_{y+1} ≥ 1`: a jump record has positive height (Lemma 6)
      rw [hkk]
      have := (jump_records c).1 k hk
      omega
    · -- the least height over a smaller set is at least as large: `a_{y+1} ≤ a_{y+2}`
      rw [hkk, hkk₂]
      exact (hmin k₂ hk₂ (by omega)).1
  refine ⟨hrec, fun y => ?_, fun y hy => ⟨?_, ?_⟩⟩
  · -- every `m_y` is a jump record
    obtain ⟨⟨k, hkm, hk, -⟩, -⟩ := hrec y y.pos
    show IsJumpRecord c (recordCell c y).toPNat'
    rwa [← hkm, PNat.coe_toPNat']
  · -- `m_y ≥ m_{y-1} + 2`, the records read as cells
    rw [chainCell_recordCell c hc, chainCell_recordCell c hc]
    exact (hrec y hy).2.1
  · -- with `a_0 := 0`, heights that never decrease give debts that never decrease
    refine chainDebt_le_of_height_le c _ ?_ (fun y hy => ?_) y hy
    · show 0 ≤ height c (recordCell c ((1 : ℕ+) : ℕ)).toPNat'
      exact (show (0 : ℤ) ≤ 1 by norm_num).trans (hrec 1 le_rfl).2.2.1
    · show height c (recordCell c (y.toPNat' : ℕ)).toPNat' ≤
        height c (recordCell c ((y + 1).toPNat' : ℕ)).toPNat'
      rw [PNat.toPNat'_coe (show 0 < y by omega), PNat.toPNat'_coe (show 0 < y + 1 by omega)]
      exact (hrec y hy).2.2.2

/-! ## Lemma 9 (ii) and (iii): the phases and the observation times -/

/-- The first step of the proof of Lemma 9(ii): from `m_0 = 0` and `m_y ≥ m_{y-1} + 2`, `m_y ≥ 2y`
for every `y`, by induction on `y`, for a record chain. -/
theorem two_mul_le_chainCell (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) (y : ℕ) :
    2 * y ≤ chainCell m y := by
  induction y with
  | zero => omega
  | succ y ih =>
    have := (hm.2 (y + 1) (by omega)).1
    rw [Nat.add_sub_cancel] at this
    omega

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

Proof, as in the paper: from `m_0 = 0` and `m_y ≥ m_{y-1} + 2`, `m_y ≥ 2y` by induction on `y`
(`two_mul_le_chainCell`), and `D̂_y - D̂_{y-1} = (m_y - m_{y-1}) - 1 ≥ 1` (the subtractions in `ℕ`
are exact, since `m_{y-1} ≥ 2(y - 1)`). In a record chain `δ̂_y ≥ δ̂_{y-1}`, and both debts are
even, so `(δ̂_y - δ̂_{y-1})/2` is a non-negative integer. The hover takes `δ̂_y - δ̂_{y-1}` steps
and the march `D̂_y - D̂_{y-1}` steps, together `T_y - T_{y-1}`, at least the march's
`D̂_y - D̂_{y-1} ≥ 1`.
-/
theorem walkAlong_phases (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) (y : ℕ)
    (hy : 1 ≤ y) :
    2 * y ≤ chainCell m y ∧
    chainDisp m (y - 1) + 1 ≤ chainDisp m y ∧ chainDebt c m (y - 1) ≤ chainDebt c m y ∧
    Even (chainDebt c m y - chainDebt c m (y - 1)) ∧
    chainTime c m (y - 1) + 2 * ((chainDebt c m y - chainDebt c m (y - 1)) / 2) +
        (chainDisp m y - chainDisp m (y - 1)) = chainTime c m y ∧
    chainTime c m (y - 1) + 1 ≤ chainTime c m y := by
  -- `m_y ≥ 2y`, by induction on `y`, from `m_0 = 0` and `m_y ≥ m_{y-1} + 2`
  have h2y := two_mul_le_chainCell c m hm y
  have h2y' := two_mul_le_chainCell c m hm (y - 1)
  obtain ⟨hsp, hδ⟩ := hm.2 y hy
  -- `D̂_y - D̂_{y-1} = (m_y - m_{y-1}) - 1 ≥ 1`
  have hD : chainDisp m (y - 1) + 1 ≤ chainDisp m y := by
    unfold chainDisp
    omega
  -- in a record chain `δ̂_y ≥ δ̂_{y-1}`, and both debts are even by definition, so the hover's
  -- round trips take `δ̂_y - δ̂_{y-1}` steps
  have hev : (chainDebt c m y - chainDebt c m (y - 1)) % 2 = 0 := by
    unfold chainDebt
    split_ifs <;> omega
  -- the hover and the march take `T_y - T_{y-1} ≥ D̂_y - D̂_{y-1} ≥ 1` steps together
  refine ⟨h2y, hD, hδ, Nat.even_iff.mpr hev, ?_, ?_⟩ <;> unfold chainTime <;> omega

/-- **Lemma 9 (iii)**

> For every $y\ge1$, (i) applies to the record walk, while (ii)–(iv) apply to the walk along any
> record chain: … $T_y=c(m_y)$ if $a_y+y$ is even, and $T_y=c(m_y)-1$ if it is odd;

Formal reading: for every record chain `m` and every start `y`: `T_y = c(m_y)` if `a_y + y` is even,
and `T_y = c(m_y) - 1` if it is odd (`c(m_y) - 1` is exact in `ℕ`).

Proof, as in the paper: if `a_y + y` is even, then `δ̂_y = a_y + y` and
`T_y = (m_y - y) + (a_y + y) = m_y + a_y = c(m_y)`; if it is odd, then `δ̂_y = a_y + y - 1` and
`T_y = c(m_y) - 1`. The definitions compute `D̂_y` and `δ̂_y` in `ℕ`; `m_y ≥ 2y` by (ii)
(`two_mul_le_chainCell`) and `a_y ≥ 1` by Lemma 6, since `m_y` is a jump record, so the subtraction
`m_y - y` and the `toNat` of `a_y + y` are exact.
-/
theorem walkAlong_times (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) (y : ℕ+) :
    (Even (height c (m y) + (y : ℤ)) → chainTime c m y = (c (m y) : ℕ)) ∧
    (Odd (height c (m y) + (y : ℤ)) → chainTime c m y = (c (m y) : ℕ) - 1) := by
  -- by (ii), `m_y ≥ 2y`, and by Lemma 6, `a_y ≥ 1`, since `m_y` is a jump record: the subtraction
  -- and the `toNat` below are exact
  have h2y := two_mul_le_chainCell c m hm y
  rw [chainCell_coe] at h2y
  have h1 := (jump_records c).1 _ (hm.1 y)
  have ha : height c (m y) = ((c (m y) : ℕ) : ℤ) - ((m y : ℕ) : ℤ) := rfl
  unfold chainTime chainDisp
  rw [chainCell_coe, chainDebt_of_ne_zero c m y.ne_zero, PNat.coe_toPNat']
  constructor
  · -- `a_y + y` even: `δ̂_y = a_y + y`, and `T_y = m_y + a_y = c(m_y)`
    rintro ⟨r, hr⟩
    omega
  · -- `a_y + y` odd: `δ̂_y = a_y + y - 1`, and `T_y = c(m_y) - 1`
    rintro ⟨r, hr⟩
    omega

/-- The observation times increase, `T_{y-1} < T_y` for `y ≥ 1` (Lemma 9(ii)), for a record
chain. -/
theorem chainTime_strictMono (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) :
    StrictMono (chainTime c m) :=
  strictMono_nat_of_lt_succ fun y => by
    have h := (walkAlong_phases c m hm (y + 1) (by omega)).2.2.2.2.2
    rw [Nat.add_sub_cancel] at h
    omega

/-- Observations happen at positive times: `T_y ≥ 1` for `y ≥ 1` (Lemma 9(ii)), for a record
chain. -/
theorem one_le_chainTime (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) {y : ℕ}
    (hy : 1 ≤ y) : 1 ≤ chainTime c m y := by
  have := (walkAlong_phases c m hm y hy).2.2.2.2.2
  omega

/-! ## Lemma 9 (iv): the displacement, for any plan -/

/-- A plan of hovers and marches (Definition 8): planned displacements `pD y` and debts `pδ y`,
`y = 0, 1, 2, …`, with `pD (y-1) + 1 ≤ pD y`, `pδ (y-1) ≤ pδ y` and `pδ y - pδ (y-1)` even for every
`y ≥ 1`, the facts that Lemma 9(ii) proves for a record chain (`isPlan_chain`). A walk through the
plan that is at `pD 0` at time `planTime pD pδ 0` goes from `pD (y-1)` at time
`planTime pD pδ (y-1)` to `pD y` at time `planTime pD pδ y` (`displacement_planMove`). -/
def IsPlan (pD pδ : ℕ → ℕ) : Prop :=
  ∀ y, 1 ≤ y → pD (y - 1) + 1 ≤ pD y ∧ pδ (y - 1) ≤ pδ y ∧ Even (pδ y - pδ (y - 1))

/-- The time `T_y = pD y + pδ y` of a plan (Definition 8), at which a walk through the plan that is
at `pD 0` at `T_0` reaches the displacement `pD y`, with the debt `pδ y`. -/
def planTime (pD pδ : ℕ → ℕ) (y : ℕ) : ℕ :=
  pD y + pδ y

open Classical in
/-- The move at time `t` of the walk through the plan `(pD, pδ)`, Definition 8's moves: in the
interval `T_{y-1} < t ≤ T_y` it first hovers, `pδ y - pδ (y-1)` steps alternating right and left,
and then marches, all right steps; so `-1` exactly when `t = T_{y-1} + j` with `j` even and
`1 ≤ j ≤ pδ y - pδ (y-1)`. -/
noncomputable def planMove (pD pδ : ℕ → ℕ) (t : ℕ) : ℤˣ :=
  if ∃ y, 1 ≤ y ∧ planTime pD pδ (y - 1) < t ∧
      t ≤ planTime pD pδ (y - 1) + (pδ y - pδ (y - 1)) ∧
      Even (t - planTime pD pδ (y - 1)) then -1 else 1

/-- The walk along a sequence `m` is the walk through its plan, `(D̂_y, δ̂_y)` (Definition 8). -/
theorem chainMove_eq_planMove (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) :
    chainMove c m = planMove (chainDisp m) (chainDebt c m) :=
  rfl

/-- A record chain gives a plan (Lemma 9(ii)): `D̂_{y-1} + 1 ≤ D̂_y`, `δ̂_{y-1} ≤ δ̂_y`, and
`δ̂_y - δ̂_{y-1}` is even, for every `y ≥ 1`. -/
theorem isPlan_chain (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) :
    IsPlan (chainDisp m) (chainDebt c m) := fun y hy =>
  let h := walkAlong_phases c m hm y hy
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The times of a plan increase, `T_{y-1} < T_y` for `y ≥ 1`, since `pD (y-1) < pD y` and
`pδ (y-1) ≤ pδ y`. -/
theorem planTime_strictMono {pD pδ : ℕ → ℕ} (hP : IsPlan pD pδ) : StrictMono (planTime pD pδ) :=
  strictMono_nat_of_lt_succ fun y => by
    obtain ⟨hD, hδ, -⟩ := hP (y + 1) (by omega)
    rw [Nat.add_sub_cancel] at hD hδ
    unfold planTime
    omega

/-- The first sentence of the proof of Lemma 9(iv), for any plan: every time `t` after the plan's
start `T_0` lies in an interval `T_{y-1} < t ≤ T_y`, for the least `y` with `t ≤ T_y`, since the
times increase, so `T_y ≥ y`. -/
theorem exists_mem_interval {pD pδ : ℕ → ℕ} (hP : IsPlan pD pδ) {t : ℕ}
    (ht : planTime pD pδ 0 < t) :
    ∃ y, 1 ≤ y ∧ planTime pD pδ (y - 1) < t ∧ t ≤ planTime pD pδ y := by
  classical
  have hex : ∃ y, t ≤ planTime pD pδ y := ⟨t, (planTime_strictMono hP).id_le t⟩
  have h1 : 1 ≤ Nat.find hex := by
    by_contra h0
    have h := Nat.find_spec hex
    rw [show Nat.find hex = 0 by omega] at h
    omega
  refine ⟨Nat.find hex, h1, ?_, Nat.find_spec hex⟩
  have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  omega

/-- The intervals of a plan do not overlap: a time `t` lies in at most one interval
`T_{y-1} < t ≤ T_y`, since the times increase. -/
theorem eq_of_mem_interval {pD pδ : ℕ → ℕ} (hP : IsPlan pD pδ) {y y' t : ℕ}
    (ht : planTime pD pδ (y - 1) < t ∧ t ≤ planTime pD pδ y)
    (ht' : planTime pD pδ (y' - 1) < t ∧ t ≤ planTime pD pδ y') : y = y' := by
  have hmono := (planTime_strictMono hP).monotone
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono (show y ≤ y' - 1 by omega)
    omega
  · have := hmono (show y' ≤ y - 1 by omega)
    omega

/-- The moves in the interval `T_{y-1} < t ≤ T_y` of a plan (Definition 8): at such a time `t` the
walk steps left (`-1`) exactly when `t` lies in the hover, `t ≤ T_{y-1} + (pδ y - pδ (y-1))`, at an
even offset `t - T_{y-1}` (the second step of a round trip), and steps right otherwise. `planMove`
asks whether `t` lies at an even offset in the hover of some `y'`; that `y'` is `y`, since a hover
ends within its interval and the intervals do not overlap (`eq_of_mem_interval`). -/
theorem planMove_interval {pD pδ : ℕ → ℕ} (hP : IsPlan pD pδ) {y t : ℕ}
    (hy : 1 ≤ y) (ht : planTime pD pδ (y - 1) < t) (ht' : t ≤ planTime pD pδ y) :
    (planMove pD pδ t : ℤ) =
      if t ≤ planTime pD pδ (y - 1) + (pδ y - pδ (y - 1)) ∧
          Even (t - planTime pD pδ (y - 1)) then -1 else 1 := by
  by_cases hcond : t ≤ planTime pD pδ (y - 1) + (pδ y - pδ (y - 1)) ∧
      Even (t - planTime pD pδ (y - 1))
  · -- `t` lies at an even offset in the hover of `y`: a left step
    rw [ite_eq_left hcond, planMove, ite_eq_left]
    · simp
    · exact ⟨y, hy, ht, hcond⟩
  · -- otherwise `t` lies at an even offset in no hover: the hover of a `y'` ends within its
    -- interval, and the intervals do not overlap, so `y' = y`
    rw [ite_eq_right hcond, planMove, ite_eq_right]
    · simp
    · rintro ⟨y', hy', ht₁, ht₂, hev⟩
      obtain ⟨hD', hδ', -⟩ := hP y' hy'
      obtain rfl : y' = y := eq_of_mem_interval hP
        ⟨ht₁, by unfold planTime at ht₂ ⊢; omega⟩ ⟨ht, ht'⟩
      exact hcond ⟨ht₂, hev⟩

/-- The displacement in the interval `T_{y-1} < t ≤ T_y` of a plan (the proof of Lemma 9(iv):
"During a hover it leaves `D̂_{y-1}` for `D̂_{y-1} + 1` and comes back, and during a march it only
moves right"), for moves `d` that follow the plan in the interval: at the time `T_{y-1} + j ≤ T_y`,
the displacement is its value at `T_{y-1}` plus `j mod 2` during the hover
(`j ≤ pδ y - pδ (y-1)`), and plus `j - (pδ y - pδ (y-1))` during the march. -/
theorem displacement_planMove_interval {pD pδ : ℕ → ℕ} (hP : IsPlan pD pδ) {d : ℕ → ℤˣ}
    {y : ℕ} (hy : 1 ≤ y)
    (hd : ∀ t, planTime pD pδ (y - 1) < t → t ≤ planTime pD pδ y → d t = planMove pD pδ t)
    {j : ℕ} (hj : planTime pD pδ (y - 1) + j ≤ planTime pD pδ y) :
    displacement d (planTime pD pδ (y - 1) + j) =
      displacement d (planTime pD pδ (y - 1)) +
        if j ≤ pδ y - pδ (y - 1) then ((j % 2 : ℕ) : ℤ)
        else ((j - (pδ y - pδ (y - 1)) : ℕ) : ℤ) := by
  obtain ⟨-, -, hev⟩ := hP y hy
  rw [Nat.even_iff] at hev
  induction j with
  | zero => simp
  | succ j ih =>
    -- one more step in the interval: right, or left at an even offset in the hover
    have hstep := planMove_interval hP hy (t := planTime pD pδ (y - 1) + j + 1) (by omega)
      (by omega)
    rw [show planTime pD pδ (y - 1) + (j + 1) = planTime pD pδ (y - 1) + j + 1 from rfl,
      displacement_succ, ih (by omega), hd (planTime pD pδ (y - 1) + j + 1) (by omega) (by omega),
      hstep]
    simp only [Nat.even_iff]
    split_ifs <;> omega

/-- The proof of Lemma 9(iv), for any plan and moves `d` that follow it after its start `T_0`: by
induction on `y`, the march for `y` ends at time `T_y` at the displacement
`D_{T_0} + (pD y - pD 0)`, and the displacement never drops below its value `D_{T_0}` at the start.
-/
theorem displacement_planMove {pD pδ : ℕ → ℕ} (hP : IsPlan pD pδ) {d : ℕ → ℤˣ}
    (hd : ∀ t, planTime pD pδ 0 < t → d t = planMove pD pδ t) :
    (∀ y, displacement d (planTime pD pδ y) =
      displacement d (planTime pD pδ 0) + ((pD y : ℤ) - pD 0)) ∧
    ∀ t, planTime pD pδ 0 ≤ t → displacement d (planTime pD pδ 0) ≤ displacement d t := by
  have hmono := (planTime_strictMono hP).monotone
  -- the planned displacements never decrease
  have hDmono : ∀ y, pD 0 ≤ pD y := by
    intro y
    induction y with
    | zero => exact le_rfl
    | succ y ih =>
      obtain ⟨hD, -, -⟩ := hP (y + 1) (by omega)
      rw [Nat.add_sub_cancel] at hD
      omega
  -- the march for `y` ends at the displacement `D_{T_0} + (pD y - pD 0)` at time `T_y`
  have hend : ∀ y, displacement d (planTime pD pδ y) =
      displacement d (planTime pD pδ 0) + ((pD y : ℤ) - pD 0) := by
    intro y
    induction y with
    | zero => simp
    | succ y ih =>
      obtain ⟨hD, hδ, hev⟩ := hP (y + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hD hδ hev
      rw [Nat.even_iff] at hev
      have hTle : planTime pD pδ y ≤ planTime pD pδ (y + 1) := hmono (Nat.le_succ y)
      have hT : planTime pD pδ y + (pδ (y + 1) - pδ y) + (pD (y + 1) - pD y) =
          planTime pD pδ (y + 1) := by
        unfold planTime
        omega
      have h := displacement_planMove_interval hP (y := y + 1) (by omega)
        (fun t ht _ => hd t (lt_of_le_of_lt (hmono (Nat.zero_le _)) ht))
        (j := planTime pD pδ (y + 1) - planTime pD pδ y) (by simp only [Nat.add_sub_cancel]; omega)
      simp only [Nat.add_sub_cancel] at h
      rw [Nat.add_sub_of_le hTle, ih] at h
      rw [h]
      split_ifs <;> omega
  refine ⟨hend, fun t ht => ?_⟩
  -- every later time lies in an interval, where the displacement is at least its value at the start
  -- of the interval, `D_{T_0} + (pD (y-1) - pD 0) ≥ D_{T_0}`
  rcases Nat.eq_or_lt_of_le ht with rfl | ht
  · exact le_rfl
  · obtain ⟨y, hy, ht₁, ht₂⟩ := exists_mem_interval hP ht
    have h := displacement_planMove_interval hP hy
      (fun t' ht' _ => hd t' (lt_of_le_of_lt (hmono (Nat.zero_le _)) ht'))
      (j := t - planTime pD pδ (y - 1)) (by omega)
    rw [Nat.add_sub_of_le ht₁.le, hend] at h
    rw [h]
    have := hDmono (y - 1)
    split_ifs <;> omega

/-- **Lemma 9 (iv)**

> For every $y\ge1$, (i) applies to the record walk, while (ii)–(iv) apply to the walk along any
> record chain: … the displacement never becomes negative, and at time $T_y$ it equals $\hat D_y$.

Formal reading: for every record chain `m`, the displacement `D_t = d_1 + ⋯ + d_t` of the walk along
`m` is `≥ 0` at every time `t`, and equals `D̂_y` at time `T_y` for every `y ≥ 1`.

Proof, as in the paper, for the plan of the chain (`isPlan_chain`: by (ii), `D̂_{y-1} + 1 ≤ D̂_y`,
`δ̂_{y-1} ≤ δ̂_y`, and `δ̂_y - δ̂_{y-1}` is even), through which the walk along `m` goes
(`chainMove_eq_planMove`): by (ii), `T_y ≥ T_{y-1} + 1` for every `y`, so every time `t ≥ 1` lies in
an interval `T_{y-1} < t ≤ T_y` (`exists_mem_interval`). The walk starts at displacement `0`. During
a hover it leaves `D̂_{y-1}` for `D̂_{y-1} + 1` and comes back, and during a march it only moves
right (`displacement_planMove_interval`, through the moves in the interval, `planMove_interval`);
so, by induction on `y`, the displacement never drops below `0`, and the march for `y` ends at the
displacement `D̂_y` at time `T_{y-1} + (T_y - T_{y-1}) = T_y` (`displacement_planMove`).
-/
theorem walkAlong_displacement (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) :
    (∀ t, 0 ≤ displacement (chainMove c m) t) ∧
    ∀ y, 1 ≤ y → displacement (chainMove c m) (chainTime c m y) = chainDisp m y := by
  -- the walk along `m` is the walk through the plan of the chain, which starts at time `T_0 = 0`,
  -- at displacement `0`
  obtain ⟨hend, hpos⟩ := displacement_planMove (isPlan_chain c m hm) (d := chainMove c m)
    fun _ _ => rfl
  have h0 : planTime (chainDisp m) (chainDebt c m) 0 = 0 := chainTime_zero c m
  have hD0 : chainDisp m 0 = 0 := by simp [chainDisp, chainCell]
  refine ⟨fun t => ?_, fun y _ => ?_⟩
  · have := hpos t (by omega)
    rwa [h0, displacement_zero] at this
  · have := hend y
    rw [h0, displacement_zero, hD0] at this
    show displacement (chainMove c m) (planTime (chainDisp m) (chainDebt c m) y) = chainDisp m y
    rw [this]
    omega

/-! ## Equation (2): what observation `y` shows -/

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

Proof, as in the paper: the displacement at time `T_y` is `m_y - y` by Lemma 9(iv), the time is
`c(m_y)` or `c(m_y) - 1` by (iii), and `y < m_y` by (ii) (`m_y ≥ 2y`); `m_y` is a jump record, since
`m` is a record chain; so Lemma 7, with `m = m_y`, `T = T_y` and the walk's displacements, splits
the starts as in (2).
-/
theorem observation_split (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m) (y : ℕ+) :
    (IsJumpRecord c (m y) ∧ y < m y ∧
      displacement (chainMove c m) (chainTime c m y) = (m y : ℤ) - (y : ℤ) ∧
      (c (m y) : ℕ) - 1 ≤ chainTime c m y ∧ chainTime c m y ≤ (c (m y) : ℕ)) ∧
    (∀ x : ℕ+, x < y → observationReport c m y x = true) ∧ observationReport c m y y = false := by
  -- `y < m_y` by (ii), since `m_y ≥ 2y`
  have h2y := two_mul_le_chainCell c m hm y
  rw [chainCell_coe] at h2y
  have hym : y < m y := by
    rw [← PNat.coe_lt_coe]
    have := y.pos
    omega
  -- the displacement is `m_y - y` by (iv)
  have hD : displacement (chainMove c m) (chainTime c m y) = (m y : ℤ) - (y : ℤ) := by
    rw [(walkAlong_displacement c m hm).2 y y.pos]
    unfold chainDisp
    rw [chainCell_coe]
    omega
  -- the time is `c(m_y)` or `c(m_y) - 1` by (iii)
  have hT : (c (m y) : ℕ) - 1 ≤ chainTime c m y ∧ chainTime c m y ≤ (c (m y) : ℕ) := by
    obtain ⟨he, ho⟩ := walkAlong_times c m hm y
    rcases Int.even_or_odd (height c (m y) + (y : ℤ)) with h | h
    · rw [he h]
      omega
    · rw [ho h]
      omega
  -- so Lemma 7 applies, with `m = m_y`
  obtain ⟨hno, hyes⟩ := reading_a_jump_record c (m y) (hm.1 y) y hym (chainTime c m y) hT
    (displacement (chainMove c m)) hD
  exact ⟨⟨hm.1 y, hym, hD, hT⟩, hyes, hno⟩

/-! ## Theorem 10: walks along record chains win -/

/-- The consistent-start set `S_t` of the walk along `m` against the start `x` (Definition 3): the
starts that, under the walk's displacements (fixed in advance, Definition 8), would have stayed on
the track and reproduced every report of `x` through time `t`. While the play of `walkAlong c m`
against `x` is running, this is the play's `S_t` (`walkAlong_consistentStarts`). -/
def walkAlongStarts (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (x : ℕ+) (t : ℕ) : Set ℕ+ :=
  consistentStarts c (displacement (chainMove c m))
    (fun s => report c (x + displacement (chainMove c m) s) s) t

/-- Monotonicity (Section 4) for the walk along `m`: no start ever re-enters `S`. -/
theorem walkAlongStarts_antitone (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (x : ℕ+) :
    Antitone (walkAlongStarts c m x) :=
  consistentStarts_antitone c _ _

/-- Non-emptiness (Section 4) for the walk along a record chain: `x^* ∈ S_t` at every time, since
the true start reproduces its own reports, and stays on the track since the walk keeps the
displacement non-negative (Lemma 9(iv)). The end of the step *The rivals are eliminated* of the
proof of Theorem 10 uses it, to conclude `S_t = {x^*}`. -/
theorem self_mem_walkAlongStarts (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m)
    (x : ℕ+) (t : ℕ) : x ∈ walkAlongStarts c m x t := by
  intro s _ _
  refine ⟨?_, rfl⟩
  have := (walkAlong_displacement c m hm).1 s
  have := x.pos
  omega

/-- A start that is still in `S_t` at a time `t ≥ T_y` reported, at observation `y`, what the
trolley reported (the read at time `T_y` is one of the reports it reproduced), for a record chain.
The proof of Theorem 10 uses it in the contrapositive: a start whose report at observation `y`
differs from the trolley's has left `S` at time `T_y`. -/
theorem observationReport_eq_of_mem_walkAlongStarts (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+)
    (hm : IsRecordChain c m) {x z y : ℕ+} {t : ℕ} (hz : z ∈ walkAlongStarts c m x t)
    (hyt : chainTime c m y ≤ t) : observationReport c m y z = observationReport c m y x :=
  (hz (chainTime c m y) (one_le_chainTime c m hm y.pos) hyt).2

/-- When the walk along `m` moves on a history `h`, it makes the walk's move `d_{t+1}`, where `t` is
the length of `h` (Definition 8). -/
theorem walkAlong_move {c : Equiv.Perm ℕ+} {m : ℕ+ → ℕ+} {h : List Bool} {d : ℤˣ}
    (hσ : walkAlong c m h = .move d) : d = chainMove c m (h.length + 1) := by
  dsimp only [walkAlong] at hσ
  by_cases hS : ∃ z, consistentStartsOfHistory c (displacement (chainMove c m)) h = {z}
  · rw [dite_eq_left hS] at hσ
    cases hσ
  · rw [dite_eq_right hS] at hσ
    exact (Action.move.inj hσ).symm

/-- The bridge between Section 4 and the walk along `m`: along a play of `walkAlong c m` running at
stage `t` with the history `h`, the moves of `walkAlong c m` on the prefixes of `h` (`historyMove`)
are the walk's moves `d_s`, `1 ≤ s ≤ t`. The walk computes `S_t` with its own displacements, and
Section 4's `consistentStarts_eq_consistentStartsOfHistory` with those of `historyMove`; this lemma
makes the two agree (`walkAlong_consistentStarts`). -/
theorem historyMove_walkAlong {c : Equiv.Perm ℕ+} {m : ℕ+ → ℕ+} {x : ℕ+} {t : ℕ} {D : ℤ}
    {h : List Bool} (hplay : play c (walkAlong c m) x t = .running D h) {s : ℕ} (hs : 1 ≤ s)
    (hst : s ≤ t) : historyMove (walkAlong c m) h s = chainMove c m s := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  -- the play was running at stage `s + 1`, after a move made at stage `s` on the history `h.take s`
  obtain ⟨D', hD'⟩ := play_running_take hplay hst
  obtain ⟨D₀, h₀, d, hrun, hσ, -, -, -⟩ := play_succ_eq_running hD'
  obtain ⟨D'', hD''⟩ := play_running_take hplay (show s ≤ t by omega)
  obtain ⟨-, rfl⟩ := PlayState.running.inj (hD''.symm.trans hrun)
  have hlen : (h.take s).length = s := play_running_length hD''
  -- that move is the walk's `d_{s+1}`
  simp only [historyMove, Nat.add_sub_cancel, hσ]
  rw [walkAlong_move hσ, hlen]

/-- `S_t` is Bob's information, for the walk along `m` (the remark after Definition 8: the decision
to guess depends on the report history through `S_t`, which Bob can evaluate, Section 4): along a
play of `walkAlong c m` against `x` running at stage `t` with the history `h`, the play's
displacements are the walk's through time `t`, the play's consistent-start set `S_t` is
`walkAlongStarts c m x t`, and so is the set that the walk computes from `h`. -/
theorem walkAlong_consistentStarts {c : Equiv.Perm ℕ+} {m : ℕ+ → ℕ+} {x : ℕ+} {t : ℕ} {D : ℤ}
    {h : List Bool} (hplay : play c (walkAlong c m) x t = .running D h) :
    (∀ s, s ≤ t → displacement (playMove c (walkAlong c m) x) s =
      displacement (chainMove c m) s) ∧
    consistentStarts c (displacement (playMove c (walkAlong c m) x))
        (fun s => report c (x + displacement (playMove c (walkAlong c m) x) s) s) t =
      walkAlongStarts c m x t ∧
    consistentStartsOfHistory c (displacement (chainMove c m)) h = walkAlongStarts c m x t := by
  obtain ⟨hdisp, hS⟩ := consistentStarts_eq_consistentStartsOfHistory c (walkAlong c m) x t hplay
  have hlen := play_running_length hplay
  -- along the history, the moves of `walkAlong c m` are the walk's (the bridge)
  have hwalk : ∀ s, s ≤ t → displacement (historyMove (walkAlong c m) h) s =
      displacement (chainMove c m) s := fun s hst =>
    displacement_congr fun k hk hks => historyMove_walkAlong hplay hk (hks.trans hst)
  have h1 : ∀ s, s ≤ t → displacement (playMove c (walkAlong c m) x) s =
      displacement (chainMove c m) s := fun s hst => (hdisp s hst).trans (hwalk s hst)
  have h2 : consistentStarts c (displacement (playMove c (walkAlong c m) x))
      (fun s => report c (x + displacement (playMove c (walkAlong c m) x) s) s) t =
      walkAlongStarts c m x t :=
    consistentStarts_congr fun s _ hst => ⟨h1 s hst, by simp only [h1 s hst]⟩
  refine ⟨h1, h2, ?_⟩
  rw [← h2, hS]
  unfold consistentStartsOfHistory
  rw [hlen]
  exact consistentStarts_congr fun s _ hst => ⟨(hwalk s hst).symm, rfl⟩

/-- The second paragraph of the proof of Theorem 10, for a record chain: the walk keeps the
displacement non-negative (Lemma 9(iv)), so the trolley never reaches the cliff, and the play goes
on until Bob guesses; by the win condition of Section 4 (`consistentStarts_singleton_retrieves`) it
therefore suffices that `S_t` is a singleton at some time: at the first such time Bob guesses, and
he is right, because `x^* ∈ S_t` at every time. Up to that time the play is running with the walk's
displacements, and the set that the walk computes is the play's `S_t`
(`walkAlong_consistentStarts`), so Bob does not guess earlier. -/
theorem walkAlong_winsOn_of_singleton (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m)
    (x : ℕ+) (hS : ∃ t z, walkAlongStarts c m x t = {z}) : WinsOn c (walkAlong c m) x := by
  classical
  -- the first time `t₀` at which `S_t` is a singleton, `S_{t₀} = {z}`
  obtain ⟨z, hz⟩ := Nat.find_spec hS
  -- until then the play goes on: the trolley never reaches the cliff, and Bob does not guess
  have hrun : ∀ t ≤ Nat.find hS, ∃ h,
      play c (walkAlong c m) x t = .running (displacement (chainMove c m) t) h := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨[], by rw [displacement_zero, play_zero]⟩
    | succ t ih =>
      intro ht
      obtain ⟨h, hplay⟩ := ih (by omega)
      have hlen := play_running_length hplay
      -- the set the walk computes from `h` is `S_t`, which is not a singleton: Bob moves
      have hnot : ¬ ∃ z, consistentStartsOfHistory c (displacement (chainMove c m)) h = {z} := by
        rw [(walkAlong_consistentStarts hplay).2.2]
        exact Nat.find_min hS (by omega)
      have hmove : walkAlong c m h = .move (chainMove c m (t + 1)) := by
        dsimp only [walkAlong]
        rw [dite_eq_right hnot, hlen]
      -- the walk keeps the displacement non-negative: the trolley does not reach the cliff
      have hne : (x : ℤ) + (displacement (chainMove c m) t + chainMove c m (t + 1)) ≠ 0 := by
        have h0 := (walkAlong_displacement c m hm).1 (t + 1)
        rw [displacement_succ] at h0
        have := x.pos
        omega
      refine ⟨h ++ [report c (x + displacement (chainMove c m) (t + 1)) (t + 1)], ?_⟩
      rw [play_succ, hplay, displacement_succ]
      simp only [step, hmove, hne, ↓reduceIte, hlen]
  -- at `t₀` the play is running, its `S_{t₀}` is `{z}`, and Bob guesses the cell `z + D_{t₀}`
  obtain ⟨h, hplay⟩ := hrun _ le_rfl
  obtain ⟨hdisp, hplayS, hcomp⟩ := walkAlong_consistentStarts hplay
  have hlen := play_running_length hplay
  have hS' : ∃ z', consistentStartsOfHistory c (displacement (chainMove c m)) h = {z'} :=
    ⟨z, hcomp.trans hz⟩
  have hchoose : Classical.choose hS' = z :=
    Set.singleton_eq_singleton_iff.mp ((Classical.choose_spec hS').symm.trans (hcomp.trans hz))
  have hguess : walkAlong c m h =
      .guess (((z : ℤ) + displacement (chainMove c m) (Nat.find hS)).toNat.toPNat') := by
    dsimp only [walkAlong]
    rw [dite_eq_left hS', hchoose, hlen]
  -- he is right, by the win condition: the guessed cell is the trolley's
  obtain ⟨-, hpos, hwin⟩ := consistentStarts_singleton_retrieves c (walkAlong c m) x _ hplay z
    (hplayS.trans hz)
  rw [hdisp _ le_rfl] at hpos hwin
  refine ⟨_, hwin _ ?_ hguess⟩
  have h0 : 0 < ((z : ℤ) + displacement (chainMove c m) (Nat.find hS)).toNat := by omega
  rw [PNat.toPNat'_coe h0]
  omega

/-- The step *The trolley reports "Yes"* of the proof of Theorem 10, for a record chain: at
observation `x^* + 1` the start `x^*` is one of the smaller starts, so by equation (2) the trolley
reports "Yes" at time `T_{x^*+1}`; by clock finiteness (Proposition 5), the set
`F := S_{T_{x^*+1}}` is finite. -/
theorem walkAlong_reports_yes (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m)
    (x : ℕ+) :
    observationReport c m (x + 1) x = true ∧
      (walkAlongStarts c m x (chainTime c m (x + 1 : ℕ+))).Finite := by
  -- at observation `x + 1` the start `x` is one of the smaller starts: the trolley reports Yes
  have hyes : observationReport c m (x + 1) x = true :=
    (observation_split c m hm (x + 1)).2.1 x (PNat.lt_add_right x 1)
  -- so, by clock finiteness, `F := S_{T_{x+1}}` is finite
  have ht : 1 ≤ chainTime c m (x + 1 : ℕ+) := one_le_chainTime c m hm (x + 1 : ℕ+).pos
  exact ⟨hyes, (clock_finiteness c (displacement (chainMove c m))
    (fun s => report c (x + displacement (chainMove c m) s) s) (chainTime c m (x + 1 : ℕ+)) ht
    hyes).2 _ le_rfl⟩

/-- The step *The rivals are eliminated* of the proof of Theorem 10, for a record chain. Let
`z ∈ F = S_{T_{x^*+1}}` with `z ≠ x^*`. If `z < x^*`, then at observation `x^*`, at time
`T_{x^*} < T_{x^*+1}`, the trolley reported "No" while `z` reported "Yes", so `z` had left `S`;
hence `z > x^*`, and in fact `z > x^* + 1`, because at observation `x^* + 1` the start `x^* + 1`
reports "No" while the trolley reports "Yes". At observation `z` the start `z` reports "No", while
the trolley, started at the smaller `x^*`, reports "Yes", so `z` leaves `S` at time `T_z`. Let `b`
be the largest element of `F ∪ {x^* + 1}`. By time `T_b` every rival in `F` has left, since
`T_z ≤ T_b` (the observation times increase, Lemma 9(ii)), and no start ever re-enters `S`:
`S_t = {x^*}` from time `T_b` on. -/
theorem walkAlong_rivals_eliminated (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (hm : IsRecordChain c m)
    (x : ℕ+) : ∃ b : ℕ+, ∀ t, chainTime c m b ≤ t → walkAlongStarts c m x t = {x} := by
  obtain ⟨hyes, hF⟩ := walkAlong_reports_yes c m hm x
  have hmono := (chainTime_strictMono c m hm).monotone
  -- a rival `z ∈ F` is larger than `x + 1`
  have hrival : ∀ z ∈ walkAlongStarts c m x (chainTime c m (x + 1 : ℕ+)), z ≠ x → x + 1 < z := by
    intro z hz hzx
    rcases lt_or_gt_of_ne hzx with hlt | hgt
    · -- `z < x`: at observation `x`, at time `T_x < T_{x+1}`, the trolley reported No while `z`
      -- reported Yes, so `z` had left `S` by then
      exfalso
      have h1 := observationReport_eq_of_mem_walkAlongStarts c m hm hz
        (hmono (show (x : ℕ) ≤ ((x + 1 : ℕ+) : ℕ) by simp))
      rw [(observation_split c m hm x).2.1 z hlt, (observation_split c m hm x).2.2] at h1
      simp at h1
    · -- `z > x`, and `z ≠ x + 1`: at observation `x + 1` the start `x + 1` reports No while the
      -- trolley reports Yes
      have hgt' := (PNat.coe_lt_coe _ _).mpr hgt
      refine lt_of_le_of_ne ?_ fun heq => ?_
      · rw [← PNat.coe_le_coe, PNat.add_coe, PNat.one_coe]
        omega
      · subst heq
        have h1 := observationReport_eq_of_mem_walkAlongStarts c m hm hz le_rfl
        rw [(observation_split c m hm (x + 1)).2.2, hyes] at h1
        simp at h1
  -- at observation `z` the start `z` reports No, while the trolley, started at the smaller `x`,
  -- reports Yes: `z` leaves `S` at time `T_z`
  have hleave : ∀ z : ℕ+, x < z → ∀ t, chainTime c m z ≤ t → z ∉ walkAlongStarts c m x t := by
    intro z hxz t ht hz
    have h1 := observationReport_eq_of_mem_walkAlongStarts c m hm hz ht
    rw [(observation_split c m hm z).2.2, (observation_split c m hm z).2.1 x hxz] at h1
    simp at h1
  -- `b`, the largest element of `F ∪ {x + 1}`
  have hF' := hF.insert (x + 1)
  set b := hF'.toFinset.max' ⟨x + 1, by simp⟩ with hb
  have hle : ∀ z ∈ insert (x + 1) (walkAlongStarts c m x (chainTime c m (x + 1 : ℕ+))), z ≤ b :=
    fun z hz => hF'.toFinset.le_max' z (hF'.mem_toFinset.mpr hz)
  refine ⟨b, fun t ht => Set.eq_singleton_iff_unique_mem.mpr
    ⟨self_mem_walkAlongStarts c m hm x t, fun z hz => ?_⟩⟩
  -- `S_t ⊆ F`, since `t ≥ T_b ≥ T_{x+1}`
  have hTb := hmono ((PNat.coe_le_coe _ _).mpr (hle (x + 1) (Set.mem_insert _ _)))
  have hzF : z ∈ walkAlongStarts c m x (chainTime c m (x + 1 : ℕ+)) :=
    walkAlongStarts_antitone c m x (hTb.trans ht) hz
  -- by time `T_b` every rival in `F` has left, and no start re-enters `S`
  by_contra hzx
  have hTz := hmono ((PNat.coe_le_coe _ _).mpr (hle z (Set.mem_insert_of_mem _ hzF)))
  exact hleave z ((PNat.lt_add_right x 1).trans (hrival z hzF hzx)) t (hTz.trans ht) hz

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

Proof, as in the paper. Fix a record chain, and let Bob follow the walk along it; by Lemma 9(i), the
record walk is one such walk (`recordWalk_records`). The plan: the consistent-start set must become
finite, and then every rival left in it must be eliminated. The walk keeps the displacement
non-negative (Lemma 9(iv)), so the trolley never reaches the cliff and the play goes on until Bob
guesses; by the win condition of Section 4 it therefore suffices that `S_t` is a singleton at some
time (`walkAlong_winsOn_of_singleton`). Since the moves are fixed in advance, the proof follows the
walk, with its reports and its sets `S_t` (`walkAlongStarts`), at every time, as if Bob never
guessed: up to his guess they are those of the play (`walkAlong_consistentStarts`). The trolley
reports "Yes" at observation `x^* + 1`, so `F := S_{T_{x^*+1}}` is finite, by clock finiteness
(`walkAlong_reports_yes`); the rivals are eliminated by observation `x^*` and by their own
observations, and, since the observation times increase (`chainTime_strictMono`), `S_t = {x^*}`
from time `T_b` on (`walkAlong_rivals_eliminated`). Finally, Definition 8 fixes the moves in
advance: on every history `walkAlong c m` either moves by `chainMove c m` or guesses, and only the
guess uses the reports.
-/
theorem walks_along_record_chains_win (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) :
    (∀ m, IsRecordChain c m → ∀ x : ℕ+, WinsOn c (walkAlong c m) x) ∧
    (∀ x : ℕ+, WinsOn c (recordWalk c) x) ∧
    ∀ m, IsRecordChain c m → ∃ d : ℕ → ℤˣ, ∀ h : List Bool,
      walkAlong c m h = .move (d (h.length + 1)) ∨ ∃ g, walkAlong c m h = .guess g := by
  -- fix a record chain, and let Bob follow the walk along it
  have hwin : ∀ m, IsRecordChain c m → ∀ x : ℕ+, WinsOn c (walkAlong c m) x := by
    intro m hm x
    -- it suffices that `S_t` is a singleton at some time: `S_t = {x}` from time `T_b` on
    obtain ⟨b, hb⟩ := walkAlong_rivals_eliminated c m hm x
    exact walkAlong_winsOn_of_singleton c m hm x ⟨_, x, hb _ le_rfl⟩
  -- by Lemma 9(i), the record walk is one such walk
  refine ⟨hwin, hwin _ (recordWalk_records c hc).2, fun m _ => ⟨chainMove c m, fun h => ?_⟩⟩
  -- the moves are fixed by Definition 8 before the play starts; only the guess uses the reports
  dsimp only [walkAlong]
  split_ifs
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- The last conjunct of Theorem 10 is the definition of a fixed walk (Section 7, `IsFixedWalk`): a
strategy is a fixed walk exactly when one sequence `d_1, d_2, …` gives its move on every history of
length `m` on which it does not guess. This is the development lemma that links the two, as the
formal reading of Theorem 10 says; the two sides are the same proposition. -/
theorem isFixedWalk_iff (σ : Strategy) :
    IsFixedWalk σ ↔ ∃ d : ℕ → ℤˣ, ∀ h : List Bool,
      σ h = .move (d (h.length + 1)) ∨ ∃ g, σ h = .guess g :=
  Iff.rfl

/-- The record walk is a winning fixed walk (Section 7: "the record walk is one"), for `c` without
an identity tail: Theorem 10, for the record walk and, through Lemma 9(i), for its sequence, a
record chain, with the last conjunct read through `isFixedWalk_iff`. Section 7 uses it, with
`swapPerm_not_hasIdentityTail`, for the non-vacuity of Theorem 13(a). -/
theorem recordWalk_isFixedWalk_and_wins (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) :
    IsFixedWalk (recordWalk c) ∧ ∀ x : ℕ+, WinsOn c (recordWalk c) x :=
  ⟨(isFixedWalk_iff _).mpr ((walks_along_record_chains_win c hc).2.2 _ (recordWalk_records c hc).2),
    (walks_along_record_chains_win c hc).2.1⟩

/-! ## The Dichotomy Theorem -/

/-- **Dichotomy Theorem (Section 1)**

> Bob has a strategy guaranteeing retrieval if and only if $c$ has no *identity tail*, that is, if
> there is no $N$ with $c(n)=n$ for all $n\ge N$.

Formal reading: for every permutation `c : Equiv.Perm ℕ+`, `BobWins c` (Definition 2: one
deterministic strategy wins on every start) holds iff `c` has no identity tail. Theorem 1 gives
`→`, Theorem 10 gives `←`, and Remark 4 extends `→` to randomized strategies.

Proof, as in the paper ("Together with Theorem 1, this proves the Dichotomy Theorem", Section 6): if
Bob wins, `c` has no identity tail, by Theorem 1 (`not_bobWins_of_hasIdentityTail`); if `c` has no
identity tail, the record walk wins on every start, by Theorem 10 (`walks_along_record_chains_win`).
-/
theorem dichotomy_theorem (c : Equiv.Perm ℕ+) : BobWins c ↔ ¬ HasIdentityTail c :=
  ⟨fun hwin htail => not_bobWins_of_hasIdentityTail c htail hwin,
    fun hc => ⟨recordWalk c, (walks_along_record_chains_win c hc).2.1⟩⟩

end TrolleyRetrieval
