/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib
public import TrolleyRetrieval.Computing

/-!
# Section 8 of the paper, "Choosing records": Theorem 18 and Proposition 19

Theorem 18 (`no_rule_chooses_a_record_chain`, `no_algorithm_chooses_a_record_chain_from_programs`)
and Proposition 19 (`one_number_is_enough`), compared, with the Challenge's statements. The class
`ℐ` (`heightOneOrFiveInvolutions`) and right numbers (`IsRightNumber`) are the Challenge's
definitions, copied in `TrolleyRetrieval.Definitions`.

* The plan of the proof of Theorem 18: the first `t` records of a chain and their labels
  (`chainRecords`) determine the move at time `t` (`recordsMove`, `chainMove_eq_recordsMove`). So a
  rule that chooses records gives a rule that chooses moves (`movesFromRecords`,
  `answer_movesFromRecords`), and an algorithm given a program likewise
  (`movesFromRecordsOfProgram`, `partrec_movesFromRecordsOfProgram`).
* The involutions `W` (`sixBlocks`) and `W_B` (`sixBlocksThenPairs`, for the block end `B = 6j`):
  their running maxima, jump records and heights, so both lie in `ℐ` (`sixBlocks_mem`,
  `sixBlocksThenPairs_mem`); no record chain of `W_B` starts at or below `B`
  (`lt_chain_start_sixBlocksThenPairs`), and the fourth move of a walk along a record chain is a
  left step on `W` and a right step on `W_B` (`first_moves_sixBlocks`,
  `first_moves_sixBlocksThenPairs`). Every member of `ℐ` has record chains
  (`exists_isRecordChain_of_mem`), and a program computes `W` (`exists_program_sixBlocks`).
* Theorem 18(b): a program for the algorithm (`exists_program_of_partrec₂`), the simulation `F` of
  its first `n` steps (`simulation`, through `Nat.Partrec.Code.evaln`, with `leastFuel`), and
  Kleene's recursion theorem (`Nat.Partrec.Code.fixed_point₂`).
* Proposition 19: every permutation without an identity tail has a right number
  (`exists_isRightNumber`). The records that its proof chooses (`IsNextRightRecord`, `rightRecord`,
  `rightChain`) exist for a right `k` (`exists_isJumpRecord_height_eq`,
  `exists_isJumpRecord_height_ge`) and form a record chain (`rightChain_isRecordChain`); the
  algorithm (`oneNumberRule`, one round at a time: `rightCheckAt`, `nextRightRecordAt`) chooses
  them (`answer_oneNumberRule`) and is computable (`primrec_oneNumberRule`). The proof's last
  clauses: the walk's moves are computed from the records and their heights (`oneNumberMovesRule`),
  and Lemma 17 computes its guess (`walkInput`, `walkAlong_eq_of_isGuessAlgorithm`, with an
  algorithm that Lemma 17 provides, `exists_isGuessAlgorithm`).
-/

@[expose] public section

namespace TrolleyRetrieval

/-! ## Bounded searches -/

/-- A bounded search over `0, 1, …, L - 1` finds the least `i < L` with `p i`. -/
theorem findIdx_range_eq {p : ℕ → Bool} {L i : ℕ} (hi : i < L) (hp : p i = true)
    (hmin : ∀ j < i, p j = false) : (List.range L).findIdx p = i := by
  rw [List.findIdx_eq (by rw [List.length_range]; exact hi)]
  simp only [List.getElem_range]
  exact ⟨hp, fun j hj => hmin j hj⟩

/-- A bounded search over `0, 1, …, L - 1` that finds no `i < L` with `p i` returns `L`. -/
theorem findIdx_range_of_forall {p : ℕ → Bool} {L : ℕ} (h : ∀ j < L, p j = false) :
    (List.range L).findIdx p = L := by
  rw [List.findIdx_eq_length_of_false fun j hj => h j (List.mem_range.mp hj), List.length_range]

/-- The cell `n` is the successor of `n - 1`. -/
theorem succPNat_sub_one (n : ℕ+) : ((n : ℕ) - 1).succPNat = n :=
  PNat.eq (by rw [Nat.succPNat_coe]; have := n.pos; omega)

/-! ## The moves from the first `t` records of a chain -/

/-- The first `t` records `m_1, …, m_t` of a sequence `m` and their labels, the list of the pairs
`(m_y, c(m_y))`, `y = 1, …, t`, of natural numbers. -/
def chainRecords (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (t : ℕ) : List (ℕ × ℕ) :=
  (List.range t).map fun r => ((m r.succPNat : ℕ), (c (m r.succPNat) : ℕ))

/-- The first `t + 1` records are the first `t` and the record `m_{t+1}`. -/
theorem chainRecords_succ (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (t : ℕ) :
    chainRecords c m (t + 1) =
      chainRecords c m t ++ [((m t.succPNat : ℕ), (c (m t.succPNat) : ℕ))] := by
  simp [chainRecords, List.range_succ]

/-- `m_y` read from a list `l` of the pairs `(m_y, c(m_y))`, `y = 1, …, t`, with `m_0 = 0`
(Definition 8). -/
def recordsCell (l : List (ℕ × ℕ)) (y : ℕ) : ℕ :=
  if y = 0 then 0 else (l.getD (y - 1) (0, 0)).1

/-- `δ̂_y = 2⌊(a_y + y)/2⌋` read from a list `l` of the pairs `(m_y, c(m_y))`, with `δ̂_0 = 0`
(Definition 8): `a_y + y = (c(m_y) + y) - m_y`, computed in `ℕ`, as `chainDebt` reads it in `ℤ`
through `toNat`, exact when `m_y` is a jump record, whose height is positive (Lemma 6). -/
def recordsDebt (l : List (ℕ × ℕ)) (y : ℕ) : ℕ :=
  if y = 0 then 0 else 2 * (((l.getD (y - 1) (0, 0)).2 + y - (l.getD (y - 1) (0, 0)).1) / 2)

/-- `T_y = D̂_y + δ̂_y`, with `D̂_y = m_y - y`, read from a list `l` of the pairs `(m_y, c(m_y))`
(Definition 8). Subtraction in `ℕ`, exact for a record chain, where `m_y ≥ 2y` (Lemma 9(ii)). -/
def recordsTime (l : List (ℕ × ℕ)) (y : ℕ) : ℕ :=
  (recordsCell l y - y) + recordsDebt l y

/-- The move at time `t` of the walk along a sequence, computed from its first `t` records and their
labels, the list `l` (the plan of the proof of Theorem 18): Definition 8's move, `-1` exactly when
`t = T_{y-1} + j` with `j` even and `1 ≤ j ≤ δ̂_y - δ̂_{y-1}`, for some `1 ≤ y ≤ t`. -/
def recordsMove (l : List (ℕ × ℕ)) (t : ℕ) : ℤˣ :=
  if ∃ r ∈ List.range t, recordsTime l r < t ∧
      t ≤ recordsTime l r + (recordsDebt l (r + 1) - recordsDebt l r) ∧
      (t - recordsTime l r) % 2 = 0 then -1 else 1

/-- The plan of the proof of Theorem 18: "The first `t` records of a chain and their labels
determine the move at time `t` of the walk along that chain (Definition 8 and Lemma 9(ii))." The
move at time `t` is decided by the interval `T_{y-1} < t ≤ T_y`. The times increase (Lemma 9(ii)),
so `T_{y-1} ≥ y - 1`, and only `y ≤ t` count; and `m_y`, `δ̂_y` and `T_y` for `y ≤ t` are read
from the first `t` records and their labels. -/
theorem chainMove_eq_recordsMove {c : Equiv.Perm ℕ+} {m : ℕ+ → ℕ+} (hm : IsRecordChain c m)
    (t : ℕ) : chainMove c m t = recordsMove (chainRecords c m t) t := by
  -- for `1 ≤ y ≤ t`, the list holds the record `m_y` and its label
  have hget : ∀ y, 1 ≤ y → y ≤ t → (chainRecords c m t).getD (y - 1) (0, 0) =
      ((m y.toPNat' : ℕ), (c (m y.toPNat') : ℕ)) := by
    intro y hy1 hyt
    have hcell : (y - 1).succPNat = y.toPNat' :=
      PNat.eq (by rw [Nat.succPNat_coe, PNat.toPNat'_coe (show 0 < y by omega)]; omega)
    rw [chainRecords, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show y - 1 < t by omega), Option.map_some, Option.getD_some, hcell]
  -- so the list gives `δ̂_y` and `T_y` for `y ≤ t`
  have hdebt : ∀ y, y ≤ t → recordsDebt (chainRecords c m t) y = chainDebt c m y := by
    intro y hyt
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [recordsDebt, chainDebt]
    · rw [recordsDebt, ite_eq_right (show y ≠ 0 by omega), hget y hy hyt,
        chainDebt_of_ne_zero c m (show y ≠ 0 by omega), height]
      omega
  have htime : ∀ y, y ≤ t → recordsTime (chainRecords c m t) y = chainTime c m y := by
    intro y hyt
    unfold recordsTime chainTime chainDisp
    rw [hdebt y hyt]
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp [recordsCell, chainCell]
    · rw [recordsCell, ite_eq_right (show y ≠ 0 by omega), hget y hy hyt, chainCell,
        ite_eq_right (show y ≠ 0 by omega)]
  -- only `y ≤ t` count, since `T_{y-1} ≥ y - 1` (Lemma 9(ii))
  have hge := (chainTime_strictMono c m hm).id_le
  have hiff : (∃ y, 1 ≤ y ∧ chainTime c m (y - 1) < t ∧
      t ≤ chainTime c m (y - 1) + (chainDebt c m y - chainDebt c m (y - 1)) ∧
      Even (t - chainTime c m (y - 1))) ↔
      ∃ r ∈ List.range t, recordsTime (chainRecords c m t) r < t ∧
        t ≤ recordsTime (chainRecords c m t) r + (recordsDebt (chainRecords c m t) (r + 1) -
          recordsDebt (chainRecords c m t) r) ∧
        (t - recordsTime (chainRecords c m t) r) % 2 = 0 := by
    constructor
    · rintro ⟨y, hy1, hlt, hle, hev⟩
      have hyt : y - 1 < t := lt_of_le_of_lt (hge (y - 1)) hlt
      refine ⟨y - 1, List.mem_range.mpr hyt, ?_⟩
      rw [htime (y - 1) hyt.le, hdebt (y - 1) hyt.le, Nat.sub_add_cancel hy1,
        hdebt y (show y ≤ t by omega)]
      exact ⟨hlt, hle, Nat.even_iff.mp hev⟩
    · rintro ⟨r, hr, hlt, hle, hev⟩
      rw [List.mem_range] at hr
      rw [htime r hr.le] at hlt hle hev
      rw [hdebt r hr.le, hdebt (r + 1) (show r + 1 ≤ t by omega)] at hle
      refine ⟨r + 1, by omega, ?_⟩
      rw [Nat.add_sub_cancel]
      exact ⟨hlt, hle, Nat.even_iff.mpr hev⟩
  unfold chainMove recordsMove
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (hiff.mp h₁) h₂
  · exact absurd (hiff.mpr h₂) h₁
  · rfl

/-- Computability bookkeeping: the move computed from the records and their labels, read as the
integer `±1`, is primitive recursive (a bounded search over `y ≤ t`). -/
theorem primrec_recordsMove :
    Primrec₂ fun (l : List (ℕ × ℕ)) (t : ℕ) => ((recordsMove l t : ℤˣ) : ℤ) := by
  have hentry : Primrec₂ fun (l : List (ℕ × ℕ)) (y : ℕ) => l.getD (y - 1) (0, 0) :=
    (Primrec.list_getD (0, 0)).comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
  have hcell : Primrec₂ recordsCell := by
    unfold recordsCell
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.fst.comp hentry)
  have hdebt : Primrec₂ recordsDebt := by
    unfold recordsDebt
    exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const 0)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_div.comp
        (Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.snd.comp hentry) Primrec.snd)
          (Primrec.fst.comp hentry)) (Primrec.const 2)))
  have htime : Primrec₂ recordsTime := by
    unfold recordsTime
    exact Primrec.nat_add.comp (Primrec.nat_sub.comp hcell Primrec.snd) hdebt
  have hcond : PrimrecRel fun (r : ℕ) (p : List (ℕ × ℕ) × ℕ) => recordsTime p.1 r < p.2 ∧
      p.2 ≤ recordsTime p.1 r + (recordsDebt p.1 (r + 1) - recordsDebt p.1 r) ∧
      (p.2 - recordsTime p.1 r) % 2 = 0 := by
    have hT : Primrec fun q : ℕ × (List (ℕ × ℕ) × ℕ) => recordsTime q.2.1 q.1 :=
      htime.comp (Primrec.fst.comp Primrec.snd) Primrec.fst
    refine PrimrecPred.and (Primrec.nat_lt.comp hT (Primrec.snd.comp Primrec.snd))
      (PrimrecPred.and ?_ ?_)
    · exact Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (Primrec.nat_add.comp hT
        (Primrec.nat_sub.comp (hdebt.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.succ.comp Primrec.fst)) (hdebt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)))
    · exact Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp
        (Primrec.snd.comp Primrec.snd) hT) (Primrec.const 2)) (Primrec.const 0)
  refine (Primrec.ite ((PrimrecRel.exists_mem_list hcond).comp
    (Primrec.list_range.comp Primrec.snd) Primrec.id) (Primrec.const (-1 : ℤ))
    (Primrec.const 1)).of_eq fun p => ?_
  dsimp only [id]
  rw [recordsMove]
  by_cases h : ∃ r ∈ List.range p.2, recordsTime p.1 r < p.2 ∧
      p.2 ≤ recordsTime p.1 r + (recordsDebt p.1 (r + 1) - recordsDebt p.1 r) ∧
      (p.2 - recordsTime p.1 r) % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h]
    simp
  · rw [ite_eq_right h, ite_eq_right h]
    simp

/-! ## Choosing records gives the moves: the reduction for rules -/

/-- One more record `q` and its label, read from a list `ℓ` of labels, appended to the records `l`:
`none`, a request for more labels, if the list does not reach the cell `q`. -/
def appendRecordAt (ℓ : List ℕ+) (l : List (ℕ × ℕ)) (q : ℕ+) : Option (List (ℕ × ℕ)) :=
  if (q : ℕ) ≤ ℓ.length then some (l ++ [((q : ℕ), ((ℓ.getD ((q : ℕ) - 1) 1 : ℕ+) : ℕ))])
  else none

/-- Computability bookkeeping: appending a record and its label, read from the list, is primitive
recursive. -/
theorem primrec_appendRecordAt :
    Primrec fun x : (List ℕ+ × List (ℕ × ℕ)) × ℕ+ => appendRecordAt x.1.1 x.1.2 x.2 := by
  have hq : Primrec fun x : (List ℕ+ × List (ℕ × ℕ)) × ℕ+ => (x.2 : ℕ) :=
    primrec_pnat_val.comp Primrec.snd
  unfold appendRecordAt
  exact Primrec.ite
    (Primrec.nat_le.comp hq (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.option_some.comp (Primrec.list_concat.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.pair hq (primrec_pnat_val.comp ((Primrec.list_getD 1).comp
        (Primrec.fst.comp Primrec.fst) (Primrec.nat_sub.comp hq (Primrec.const 1)))))))
    (Primrec.const none)

/-- The first `t` records that a rule `R` chooses, each found by running `R` on the initial
segments of the list `ℓ` of labels (`answerWithin`), with their labels read from `ℓ`: `none`, a
request for more labels, while `ℓ` is too short. -/
def recordsWithin (R : ℕ+ → List ℕ+ → Option ℕ+) (ℓ : List ℕ+) : ℕ → Option (List (ℕ × ℕ))
  | 0 => some []
  | t + 1 => (recordsWithin R ℓ t).bind fun l =>
      (answerWithin R t.succPNat ℓ).bind (appendRecordAt ℓ l)

/-- The reduction of the plan of the proof of Theorem 18, for rules: "So choosing a record chain
also gives the moves of a walk along one". From a rule `R` that chooses records, the rule that,
given a time `t`, finds the first `t` records that `R` chooses and their labels, and computes from
them the move at time `t`. -/
def movesFromRecords (R : ℕ+ → List ℕ+ → Option ℕ+) (t : ℕ+) (ℓ : List ℕ+) : Option ℤˣ :=
  (recordsWithin R ℓ t).map fun l => recordsMove l t

/-- Read from the labels of `c`, the records found are those of the sequence `m` that `R` chooses
for `c`, with their labels: each record is the rule's answer (`answer_eq_of_answerWithin`), and
the list holds the labels of the cells it reaches. -/
theorem recordsWithin_labels_eq {R : ℕ+ → List ℕ+ → Option ℕ+} {c : Equiv.Perm ℕ+}
    {m : ℕ+ → ℕ+} (hR : ∀ y, answer R c y = some (m y)) {N t : ℕ} {l : List (ℕ × ℕ)}
    (h : recordsWithin R (labels c N) t = some l) : l = chainRecords c m t := by
  induction t generalizing l with
  | zero =>
    simp only [recordsWithin, Option.some.injEq] at h
    rw [← h]
    rfl
  | succ t ih =>
    rw [recordsWithin, Option.bind_eq_some_iff] at h
    obtain ⟨l₀, h₀, h⟩ := h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, h⟩ := h
    -- the record is the rule's answer, `m_{t+1}`
    have hq' := answer_eq_of_answerWithin hq
    rw [hR] at hq'
    obtain rfl := Option.some.inj hq'
    -- and its label is read from the labels of `c`
    rw [appendRecordAt] at h
    split_ifs at h with hqN
    rw [length_labels] at hqN
    have hpos := (m t.succPNat).pos
    rw [← Option.some.inj h, ih h₀, chainRecords_succ,
      getD_labels c (show (m t.succPNat : ℕ) - 1 < N by omega), succPNat_sub_one]

/-- For `N` large enough, the records found in the labels of the first `N` cells are the first `t`
records of the sequence `m` that `R` chooses for `c`: for each `y ≤ t`, the rule answers once the
list is as long as the shortest segment on which it answers `y` (`answerWithin_labels_of_le`), and
the label of `m_y` is read once the list reaches the cell `m_y`. -/
theorem exists_recordsWithin_labels {R : ℕ+ → List ℕ+ → Option ℕ+} {c : Equiv.Perm ℕ+}
    {m : ℕ+ → ℕ+} (hR : ∀ y, answer R c y = some (m y)) (t : ℕ) :
    ∃ N₀, ∀ N, N₀ ≤ N → recordsWithin R (labels c N) t = some (chainRecords c m t) := by
  induction t with
  | zero => exact ⟨0, fun N _ => by simp [recordsWithin, chainRecords]⟩
  | succ t ih =>
    obtain ⟨N₀, hN₀⟩ := ih
    -- the rule answers the start `t + 1` first on the labels of the first `N₁` cells
    obtain ⟨N₁, hN₁, -, hmin⟩ :=
      answer_eq_of_isSome (exists_isSome_of_answer_eq_some (hR t.succPNat))
    rw [hR] at hN₁
    refine ⟨max N₀ (max N₁ (m t.succPNat)), fun N hN => ?_⟩
    have hpos := (m t.succPNat).pos
    rw [recordsWithin, hN₀ N (by omega), Option.bind_some,
      answerWithin_labels_of_le hN₁.symm hmin (show N₁ ≤ N by omega), Option.bind_some,
      appendRecordAt, length_labels, ite_eq_left (show (m t.succPNat : ℕ) ≤ N by omega),
      getD_labels c (show (m t.succPNat : ℕ) - 1 < N by omega), succPNat_sub_one,
      chainRecords_succ]

/-- The reduction of the plan of the proof of Theorem 18, for rules: if `R` chooses, from the labels
of `c`, a record chain `m`, then `movesFromRecords R` chooses the moves of the walk along `m`. It
answers once a segment holds the first `t` records and their labels, and then gives the move at time
`t` (`chainMove_eq_recordsMove`); so its answer, its value on the shortest such segment, is that
move (`answer_eq_some_of_sound`). -/
theorem answer_movesFromRecords {R : ℕ+ → List ℕ+ → Option ℕ+} {c : Equiv.Perm ℕ+}
    {m : ℕ+ → ℕ+} (hm : IsRecordChain c m) (hR : ∀ y, answer R c y = some (m y)) (t : ℕ+) :
    answer (movesFromRecords R) c t = some (chainMove c m t) := by
  obtain ⟨N₀, hN₀⟩ := exists_recordsWithin_labels hR t
  refine answer_eq_some_of_sound ⟨N₀, ?_⟩ fun N d hd => ?_
  · rw [movesFromRecords, hN₀ N₀ le_rfl]
    rfl
  · rw [movesFromRecords, Option.map_eq_some_iff] at hd
    obtain ⟨l, hl, rfl⟩ := hd
    rw [recordsWithin_labels_eq hR hl, chainMove_eq_recordsMove hm]

/-! ## The involutions `W` and `W_B` -/

/-- `W(n)` of the proof of Theorem 18, on the natural numbers. The blocks `{a, …, a + 5}`,
`a = 1, 7, 13, …`, are the cells `6i + 1, …, 6i + 6`; `W` swaps the first and the last cell of each
block, `W(a) = a + 5` and `W(a + 5) = a`, and fixes every other number, `0` included. -/
def sixBlocksNat (n : ℕ) : ℕ :=
  if n % 6 = 1 then n + 5 else if n % 6 = 0 ∧ 6 ≤ n then n - 5 else n

/-- `W_B(n)` of the proof of Theorem 18, on the natural numbers, for the last cell `B = 6j` of a
block: `W(n)` for `n ≤ B`, and the swaps `W_B(B + 2k - 1) = B + 2k` and `W_B(B + 2k) = B + 2k - 1`
for every `k ≥ 1`. -/
def sixBlocksThenPairsNat (j n : ℕ) : ℕ :=
  if n ≤ 6 * j then sixBlocksNat n else if (n - 6 * j) % 2 = 1 then n + 1 else n - 1

/-- `W` is an involution. -/
theorem sixBlocksNat_sixBlocksNat (n : ℕ) : sixBlocksNat (sixBlocksNat n) = n := by
  unfold sixBlocksNat
  split_ifs <;> omega

/-- `W` maps cells to cells. -/
theorem one_le_sixBlocksNat {n : ℕ} (hn : 1 ≤ n) : 1 ≤ sixBlocksNat n := by
  unfold sixBlocksNat
  split_ifs <;> omega

/-- `W_B` is an involution: it permutes `{1, …, B}` as `W` does, and swaps the pairs beyond `B`. -/
theorem sixBlocksThenPairsNat_involutive (j n : ℕ) :
    sixBlocksThenPairsNat j (sixBlocksThenPairsNat j n) = n := by
  unfold sixBlocksThenPairsNat sixBlocksNat
  split_ifs <;> omega

/-- `W_B` maps cells to cells. -/
theorem one_le_sixBlocksThenPairsNat (j : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ sixBlocksThenPairsNat j n := by
  unfold sixBlocksThenPairsNat sixBlocksNat
  split_ifs <;> omega

/-- The involution `W` of the proof of Theorem 18 as a permutation of the cells: it swaps the labels
of the cells `a` and `a + 5` for `a = 1, 7, 13, …`, and fixes every other cell. -/
def sixBlocks : Equiv.Perm ℕ+ :=
  Function.Involutive.toPerm (fun n : ℕ+ => (sixBlocksNat n).toPNat') fun n => by
    dsimp only
    rw [PNat.toPNat'_coe (one_le_sixBlocksNat n.pos), sixBlocksNat_sixBlocksNat,
      PNat.coe_toPNat']

/-- The involution `W_B` of the proof of Theorem 18, for the last cell `B = 6j` of a block, as a
permutation of the cells: it agrees with `W` on the cells `1, …, B` and swaps the labels of
`B + 2k - 1` and `B + 2k` for every `k ≥ 1`. -/
def sixBlocksThenPairs (j : ℕ) : Equiv.Perm ℕ+ :=
  Function.Involutive.toPerm (fun n : ℕ+ => (sixBlocksThenPairsNat j n).toPNat') fun n => by
    dsimp only
    rw [PNat.toPNat'_coe (one_le_sixBlocksThenPairsNat j n.pos),
      sixBlocksThenPairsNat_involutive, PNat.coe_toPNat']

/-- The label `W(n)` of a cell. -/
theorem sixBlocks_coe (n : ℕ+) : (sixBlocks n : ℕ) = sixBlocksNat n :=
  PNat.toPNat'_coe (one_le_sixBlocksNat n.pos)

/-- The label `W_B(n)` of a cell. -/
theorem sixBlocksThenPairs_coe (j : ℕ) (n : ℕ+) :
    (sixBlocksThenPairs j n : ℕ) = sixBlocksThenPairsNat j n :=
  PNat.toPNat'_coe (one_le_sixBlocksThenPairsNat j n.pos)

/-- `W_B` agrees with `W` on the cells `1, …, B`. -/
theorem sixBlocksThenPairs_of_le {j : ℕ} {n : ℕ+} (hn : (n : ℕ) ≤ 6 * j) :
    sixBlocksThenPairs j n = sixBlocks n := by
  apply PNat.eq
  rw [sixBlocksThenPairs_coe, sixBlocks_coe, sixBlocksThenPairsNat, ite_eq_left hn]

/-- The running maximum of `W`: `M_n = 6⌈n/6⌉`, the last cell of the block that contains `n` (`0`
for `n = 0`), since `W` permutes the labels of each block among themselves and the first cell `a` of
a block has the label `a + 5`. -/
theorem runningMax_sixBlocks (n : ℕ) : runningMax sixBlocks n = 6 * ((n + 5) / 6) := by
  induction n with
  | zero => simp [runningMax]
  | succ n ih =>
    rw [runningMax_succ, ih, sixBlocks_coe, Nat.succPNat_coe]
    unfold sixBlocksNat
    split_ifs <;> omega

/-- The running maximum of `W_B`: that of `W` up to `B`, which `W_B` permutes, and beyond `B` the
cell `n` rounded up to `B` plus an even number, since `W_B` swaps the pairs `B + 2k - 1`,
`B + 2k`. -/
theorem runningMax_sixBlocksThenPairs (j n : ℕ) :
    runningMax (sixBlocksThenPairs j) n =
      if n ≤ 6 * j then 6 * ((n + 5) / 6) else 6 * j + 2 * ((n - 6 * j + 1) / 2) := by
  induction n with
  | zero => simp [runningMax]
  | succ n ih =>
    rw [runningMax_succ, ih, sixBlocksThenPairs_coe, Nat.succPNat_coe]
    unfold sixBlocksThenPairsNat sixBlocksNat
    split_ifs <;> omega

/-- The jump records of `W` (the proof of Theorem 18): just before a block the running maximum is
`a - 1`, the cell `a`, with the label `a + 5`, is then a jump record, and no other cell of the block
is one. -/
theorem isJumpRecord_sixBlocks_iff (m : ℕ+) : IsJumpRecord sixBlocks m ↔ (m : ℕ) % 6 = 1 := by
  have hm := m.pos
  unfold IsJumpRecord
  rw [runningMax_sixBlocks, sixBlocks_coe]
  unfold sixBlocksNat
  split_ifs <;> omega

/-- All jump records of `W` have height `5`. -/
theorem height_sixBlocks {m : ℕ+} (hm : IsJumpRecord sixBlocks m) : height sixBlocks m = 5 := by
  rw [isJumpRecord_sixBlocks_iff] at hm
  rw [height, sixBlocks_coe, sixBlocksNat, ite_eq_left hm]
  omega

/-- The jump records of `W_B` (the proof of Theorem 18): up to `B` those of `W`, since `W_B`
permutes `{1, …, B}`, and beyond `B` the cells `B + 1, B + 3, …`. -/
theorem isJumpRecord_sixBlocksThenPairs_iff (j : ℕ) (m : ℕ+) :
    IsJumpRecord (sixBlocksThenPairs j) m ↔
      ((m : ℕ) ≤ 6 * j ∧ (m : ℕ) % 6 = 1) ∨ (6 * j < (m : ℕ) ∧ ((m : ℕ) - 6 * j) % 2 = 1) := by
  have hm := m.pos
  unfold IsJumpRecord
  rw [runningMax_sixBlocksThenPairs, sixBlocksThenPairs_coe]
  unfold sixBlocksThenPairsNat sixBlocksNat
  split_ifs <;> omega

/-- The heights of the jump records of `W_B`: `5` up to `B`, and `1` beyond. -/
theorem height_sixBlocksThenPairs {j : ℕ} {m : ℕ+} (hm : IsJumpRecord (sixBlocksThenPairs j) m) :
    height (sixBlocksThenPairs j) m = if (m : ℕ) ≤ 6 * j then 5 else 1 := by
  rw [isJumpRecord_sixBlocksThenPairs_iff] at hm
  rw [height, sixBlocksThenPairs_coe]
  unfold sixBlocksThenPairsNat sixBlocksNat
  split_ifs <;> omega

/-- `W ∈ ℐ` (the proof of Theorem 18: "So `W ∈ ℐ`, and all its jump records have height `5`"). The
proof does not argue that `W` is an involution without an identity tail: it swaps disjoint pairs of
cells, and it moves the cell `6N + 1 ≥ N` for every `N`. -/
theorem sixBlocks_mem : sixBlocks ∈ heightOneOrFiveInvolutions := by
  refine ⟨fun n => PNat.eq ?_, ?_, fun m hm => Or.inr (height_sixBlocks hm)⟩
  · rw [sixBlocks_coe, sixBlocks_coe, sixBlocksNat_sixBlocksNat]
  · rintro ⟨N, hN⟩
    have h := congrArg PNat.val
      (hN (6 * (N : ℕ) + 1).toPNat' (by rw [← PNat.coe_le_coe, PNat.toPNat'_coe (by omega)]; omega))
    rw [sixBlocks_coe, PNat.toPNat'_coe (show 0 < 6 * (N : ℕ) + 1 by omega)] at h
    unfold sixBlocksNat at h
    split_ifs at h <;> omega

/-- `W_B ∈ ℐ` (the proof of Theorem 18: "So `W_B ∈ ℐ` as well"). The proof does not argue that
`W_B` is an involution without an identity tail: it swaps disjoint pairs of cells, and it moves the
cell `B + 2N + 1 ≥ N` for every `N`. -/
theorem sixBlocksThenPairs_mem (j : ℕ) : sixBlocksThenPairs j ∈ heightOneOrFiveInvolutions := by
  refine ⟨fun n => PNat.eq ?_, ?_, fun m hm => ?_⟩
  · rw [sixBlocksThenPairs_coe, sixBlocksThenPairs_coe, sixBlocksThenPairsNat_involutive]
  · rintro ⟨N, hN⟩
    have h := congrArg PNat.val (hN (6 * j + 2 * (N : ℕ) + 1).toPNat'
      (by rw [← PNat.coe_le_coe, PNat.toPNat'_coe (by omega)]; omega))
    rw [sixBlocksThenPairs_coe, PNat.toPNat'_coe (show 0 < 6 * j + 2 * (N : ℕ) + 1 by omega)] at h
    unfold sixBlocksThenPairsNat sixBlocksNat at h
    split_ifs at h <;> omega
  · rw [height_sixBlocksThenPairs hm]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- The formal reading of Theorem 18(a): every member of `ℐ` has record chains, by Lemma 9(i), since
it has no identity tail; with `sixBlocks_mem`, neither part of the theorem is vacuous. -/
theorem exists_isRecordChain_of_mem {c : Equiv.Perm ℕ+} (hc : c ∈ heightOneOrFiveInvolutions) :
    ∃ m, IsRecordChain c m :=
  ⟨_, (recordWalk_records c hc.2.1).2⟩

/-- No record chain of `W_B` starts at or below `B` (the proof of Theorem 18). Suppose one has
`m_1 ≤ B`, and let `y` be the last index with `m_y ≤ B`, which exists because the records of a chain
increase (`m_y ≥ 2y`, `two_mul_le_chainCell`). Then `a_y = 5` and `a_{y+1} = 1`, so
`δ̂_y = 2⌊(5 + y)/2⌋ ≥ y + 4 > y + 2 ≥ 2⌊(1 + (y + 1))/2⌋ = δ̂_{y+1}`: the debts decrease, which a
record chain does not allow. -/
theorem lt_chain_start_sixBlocksThenPairs {j : ℕ} {m : ℕ+ → ℕ+}
    (hm : IsRecordChain (sixBlocksThenPairs j) m) : 6 * j < (m 1 : ℕ) := by
  by_contra hle
  push Not at hle
  have h2 := two_mul_le_chainCell _ m hm
  have hcell : ∀ y, 1 ≤ y → chainCell m y = m y.toPNat' := fun y hy => by
    rw [chainCell, ite_eq_right (show y ≠ 0 by omega)]
  have h1 : chainCell m 1 ≤ 6 * j := by rw [hcell 1 le_rfl]; exact hle
  -- the last index `y` with `m_y ≤ B`
  obtain ⟨y, hy⟩ : ∃ y, y = Nat.findGreatest (fun y => chainCell m y ≤ 6 * j) (6 * j) :=
    ⟨_, rfl⟩
  have hB1 : 1 ≤ 6 * j := by have := h2 1; omega
  have hy1 : 1 ≤ y := by
    rw [hy]
    exact Nat.le_findGreatest (P := fun y => chainCell m y ≤ 6 * j) hB1 h1
  have hyB : chainCell m y ≤ 6 * j := by
    rw [hy]
    exact Nat.findGreatest_spec (P := fun y => chainCell m y ≤ 6 * j) hB1 h1
  have hy' : 6 * j < chainCell m (y + 1) := by
    by_cases hyy : y + 1 ≤ 6 * j
    · rw [hy] at hyy ⊢
      exact not_le.mp (Nat.findGreatest_is_greatest (P := fun y => chainCell m y ≤ 6 * j)
        (Nat.lt_succ_self _) hyy)
    · have := h2 (y + 1)
      omega
  -- `a_y = 5` and `a_{y+1} = 1`
  have ha : height (sixBlocksThenPairs j) (m y.toPNat') = 5 := by
    rw [height_sixBlocksThenPairs (hm.1 _), ite_eq_left (show (m y.toPNat' : ℕ) ≤ 6 * j by
      rw [← hcell y hy1]; exact hyB)]
  have ha' : height (sixBlocksThenPairs j) (m (y + 1).toPNat') = 1 := by
    rw [height_sixBlocksThenPairs (hm.1 _), ite_eq_right (show ¬ (m (y + 1).toPNat' : ℕ) ≤ 6 * j by
      rw [← hcell (y + 1) (by omega)]; omega)]
  -- so the debts decrease
  have hδ := (hm.2 (y + 1) (by omega)).2
  rw [Nat.add_sub_cancel, chainDebt_of_ne_zero _ _ (show y ≠ 0 by omega),
    chainDebt_of_ne_zero _ _ (show y + 1 ≠ 0 by omega), ha, ha'] at hδ
  omega

/-- The moves of the walk along a record chain up to the first observation time `T_1`
(Definition 8, through the moves of the interval `T_0 < t ≤ T_1`, `planMove_interval`): it hovers
`δ̂_1` steps, a left step at every even time, and then marches. -/
theorem chainMove_of_le_chainTime_one {c : Equiv.Perm ℕ+} {m : ℕ+ → ℕ+} (hm : IsRecordChain c m)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ chainTime c m 1) :
    (chainMove c m t : ℤ) = if t ≤ chainDebt c m 1 ∧ Even t then -1 else 1 := by
  have h0 : planTime (chainDisp m) (chainDebt c m) 0 = 0 := chainTime_zero c m
  have hd0 : chainDebt c m 0 = 0 := by simp [chainDebt]
  have h := planMove_interval (isPlan_chain c m hm) (y := 1) le_rfl
    (show planTime (chainDisp m) (chainDebt c m) (1 - 1) < t by rw [Nat.sub_self, h0]; omega) ht
  rw [← chainMove_eq_planMove, Nat.sub_self, h0, hd0, Nat.zero_add, Nat.sub_zero,
    Nat.sub_zero] at h
  exact h

/-- The fourth move of a walk along a record chain of `W` is a left step (the proof of Theorem 18):
all jump records of `W` have height `5`, so every record chain of `W` has `δ̂_1 = 2⌊(5 + 1)/2⌋ = 6`;
the walk along it thus starts with three hovers, and its first four moves are right, left, right,
left. -/
theorem first_moves_sixBlocks {m : ℕ+ → ℕ+} (hm : IsRecordChain sixBlocks m) :
    chainMove sixBlocks m 1 = 1 ∧ chainMove sixBlocks m 2 = -1 ∧ chainMove sixBlocks m 3 = 1 ∧
      chainMove sixBlocks m 4 = -1 := by
  -- `δ̂_1 = 6`, and the hover ends before `T_1`
  have hδ : chainDebt sixBlocks m 1 = 6 := by
    rw [chainDebt_of_ne_zero _ _ one_ne_zero, show (1 : ℕ).toPNat' = 1 from rfl,
      height_sixBlocks (hm.1 1)]
    rfl
  have hm1 := (hm.2 1 le_rfl).1
  have hc0 : chainCell m (1 - 1) = 0 := by simp [chainCell]
  have hc1 : chainCell m 1 = m 1 := chainCell_coe m 1
  have hT : 6 < chainTime sixBlocks m 1 := by
    unfold chainTime chainDisp
    rw [hδ, hc1]
    rw [hc0, hc1] at hm1
    omega
  have hmove : ∀ t, 1 ≤ t → t ≤ 4 →
      (chainMove sixBlocks m t : ℤ) = if t % 2 = 0 then -1 else 1 := by
    intro t ht1 ht4
    rw [chainMove_of_le_chainTime_one hm ht1 (by omega), hδ]
    simp only [Nat.even_iff]
    split_ifs <;> omega
  refine ⟨Units.ext ?_, Units.ext ?_, Units.ext ?_, Units.ext ?_⟩
  · rw [hmove 1 le_rfl (by norm_num)]; rfl
  · rw [hmove 2 (by norm_num) (by norm_num)]; rfl
  · rw [hmove 3 (by norm_num) (by norm_num)]; rfl
  · rw [hmove 4 (by norm_num) le_rfl]; rfl

/-- The fourth move of a walk along a record chain of `W_B` is a right step (the proof of Theorem
18): every record chain of `W_B` starts beyond `B` (`lt_chain_start_sixBlocksThenPairs`), and so has
`a_1 = 1` and `δ̂_1 = 2`; the walk along it thus hovers once and then marches `m_1 - 1 ≥ B` steps,
and its first four moves are right, left, right, right. -/
theorem first_moves_sixBlocksThenPairs {j : ℕ} (hj : 1 ≤ j) {m : ℕ+ → ℕ+}
    (hm : IsRecordChain (sixBlocksThenPairs j) m) :
    chainMove (sixBlocksThenPairs j) m 1 = 1 ∧ chainMove (sixBlocksThenPairs j) m 2 = -1 ∧
      chainMove (sixBlocksThenPairs j) m 3 = 1 ∧ chainMove (sixBlocksThenPairs j) m 4 = 1 := by
  -- the chain starts beyond `B`, so `a_1 = 1`, `δ̂_1 = 2`, and the march goes on beyond time `4`
  have hstart := lt_chain_start_sixBlocksThenPairs hm
  have hδ : chainDebt (sixBlocksThenPairs j) m 1 = 2 := by
    rw [chainDebt_of_ne_zero _ _ one_ne_zero, show (1 : ℕ).toPNat' = 1 from rfl,
      height_sixBlocksThenPairs (hm.1 1), ite_eq_right (show ¬ (m 1 : ℕ) ≤ 6 * j by omega)]
    rfl
  have hc1 : chainCell m 1 = m 1 := chainCell_coe m 1
  have hT : 4 < chainTime (sixBlocksThenPairs j) m 1 := by
    unfold chainTime chainDisp
    rw [hδ, hc1]
    omega
  have hmove : ∀ t, 1 ≤ t → t ≤ 4 →
      (chainMove (sixBlocksThenPairs j) m t : ℤ) = if t = 2 then -1 else 1 := by
    intro t ht1 ht4
    rw [chainMove_of_le_chainTime_one hm ht1 (by omega), hδ]
    simp only [Nat.even_iff]
    split_ifs <;> omega
  refine ⟨Units.ext ?_, Units.ext ?_, Units.ext ?_, Units.ext ?_⟩
  · rw [hmove 1 le_rfl (by norm_num)]; rfl
  · rw [hmove 2 (by norm_num) (by norm_num)]; rfl
  · rw [hmove 3 (by norm_num) (by norm_num)]; rfl
  · rw [hmove 4 (by norm_num) le_rfl]; rfl

/-! ## Theorem 18 (a): no rule chooses a record chain -/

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

Proof, as in the paper. The plan: the first `t` records of a chain and their labels determine the
move at time `t` of the walk along it (`chainMove_eq_recordsMove`), so a rule that chooses a record
chain gives one that chooses the moves of a walk along it (`answer_movesFromRecords`), and it
suffices to show that the moves cannot be chosen. `W` (`sixBlocks`) lies in `ℐ`, all its jump
records of height `5` (`sixBlocks_mem`); `W_B` (`sixBlocksThenPairs`), for the last cell `B` of a
block, agrees with `W` on the cells `1, …, B` and lies in `ℐ` as well (`sixBlocksThenPairs_mem`);
both are involutions without an identity tail, a step that the text does not write. No record chain
of `W_B` starts at or below `B` (`lt_chain_start_sixBlocksThenPairs`), and the fourth move of a walk
along a record chain is a left step on `W` and a right step on `W_B` (`first_moves_sixBlocks`,
`first_moves_sixBlocksThenPairs`). Suppose that a rule chooses the moves. On `W` it chooses a left
step as the fourth move, after reading the labels of the first `N` cells, `N` the least
(`answer_eq_of_isSome`). Take the last cell `B = 6(N + 1) ≥ N` of a block: `W_B` agrees with `W` on
the first `N` cells, so on `W_B` the rule reads the same labels and gives the same answer, a left
step (`answer_congr`), which is not the fourth move of a walk along a record chain of `W_B`.
-/
theorem no_rule_chooses_a_record_chain :
    (¬ ∃ R : ℕ+ → List ℕ+ → Option ℕ+, ∀ c ∈ heightOneOrFiveInvolutions,
      ∃ m, IsRecordChain c m ∧ ∀ y, answer R c y = some (m y)) ∧
    ¬ ∃ R : ℕ+ → List ℕ+ → Option ℤˣ, ∀ c ∈ heightOneOrFiveInvolutions,
      ∃ m, IsRecordChain c m ∧ ∀ t : ℕ+, answer R c t = some (chainMove c m t) := by
  -- choosing a record chain also gives the moves of a walk along one, and we only have to show
  -- that these moves cannot be chosen
  suffices hmoves : ¬ ∃ R : ℕ+ → List ℕ+ → Option ℤˣ, ∀ c ∈ heightOneOrFiveInvolutions,
      ∃ m, IsRecordChain c m ∧ ∀ t : ℕ+, answer R c t = some (chainMove c m t) by
    refine ⟨fun ⟨R, hR⟩ => hmoves ⟨movesFromRecords R, fun c hc => ?_⟩, hmoves⟩
    obtain ⟨m, hm, hRm⟩ := hR c hc
    exact ⟨m, hm, answer_movesFromRecords hm hRm⟩
  rintro ⟨R, hR⟩
  -- on `W` the rule chooses a left step as the fourth move, after reading the labels of the first
  -- `N` cells
  obtain ⟨m, hm, hRm⟩ := hR sixBlocks sixBlocks_mem
  have h4 : chainMove sixBlocks m (4 : ℕ+) = -1 := (first_moves_sixBlocks hm).2.2.2
  have hW : answer R sixBlocks 4 = some (-1) := by rw [hRm 4, h4]
  obtain ⟨N, hN, hs, hmin⟩ := answer_eq_of_isSome (exists_isSome_of_answer_eq_some hW)
  -- take the last cell `B = 6(N + 1)` of a block: `W_B` agrees with `W` on the first `N` cells, so
  -- on `W_B` the rule reads the same labels and gives the same answer, a left step
  have hWB : answer R (sixBlocksThenPairs (N + 1)) 4 = some (-1) := by
    rw [answer_congr hs hmin fun n hn => sixBlocksThenPairs_of_le (j := N + 1) (by omega), ← hN,
      hW]
  -- which is not the fourth move of a walk along a record chain of `W_B`
  obtain ⟨m', hm', hRm'⟩ := hR _ (sixBlocksThenPairs_mem (N + 1))
  have h4' : chainMove (sixBlocksThenPairs (N + 1)) m' (4 : ℕ+) = 1 :=
    (first_moves_sixBlocksThenPairs (by omega) hm').2.2.2
  rw [hRm' 4, h4'] at hWB
  have := congrArg (fun d : ℤˣ => (d : ℤ)) (Option.some.inj hWB)
  simp at this

/-! ## Theorem 18 (b): from programs -/

/-- The reduction of the plan of the proof of Theorem 18, for an algorithm `E` given a program `p`:
the first `t` records that `E` chooses from `p`, `E` run on the starts `y = 1, …, t`, with their
labels, which `p` computes. -/
def recordsOfProgram (E : Nat.Partrec.Code → ℕ+ →. ℕ+) (p : Nat.Partrec.Code) :
    ℕ → Part (List (ℕ × ℕ))
  | 0 => Part.some []
  | t + 1 => (recordsOfProgram E p t).bind fun l => (E p t.succPNat).bind fun q =>
      (p.eval q).map fun a => l ++ [((q : ℕ), a)]

/-- The reduction of the plan of the proof of Theorem 18, for algorithms given a program: from an
algorithm `E` that chooses records, the algorithm that, given a program `p` and a time `t`, finds
the first `t` records that `E` chooses and their labels, and computes from them the move at time
`t`. -/
def movesFromRecordsOfProgram (E : Nat.Partrec.Code → ℕ+ →. ℕ+) (p : Nat.Partrec.Code) (t : ℕ+) :
    Part ℤˣ :=
  (recordsOfProgram E p t).map fun l => recordsMove l t

/-- When `p` computes `c` and `E` chooses the sequence `m` from `p`, the records found are the first
`t` records of `m` and their labels. -/
theorem recordsOfProgram_eq {E : Nat.Partrec.Code → ℕ+ →. ℕ+} {p : Nat.Partrec.Code}
    {c : Equiv.Perm ℕ+} {m : ℕ+ → ℕ+} (hp : ∀ n : ℕ+, p.eval n = Part.some (c n : ℕ))
    (hE : ∀ y, E p y = Part.some (m y)) (t : ℕ) :
    recordsOfProgram E p t = Part.some (chainRecords c m t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [recordsOfProgram, ih, Part.bind_some, hE, Part.bind_some, hp, Part.map_some,
      chainRecords_succ]

/-- Computability bookkeeping: the reduction's algorithm is partial recursive when `E` is: the
records come from `E` and their labels from the program (`Nat.Partrec.Code.eval_part`), one start
after another (`Partrec.nat_rec`), and the move from them is primitive recursive. -/
theorem partrec_movesFromRecordsOfProgram {E : Nat.Partrec.Code → ℕ+ →. ℕ+} (hE : Partrec₂ E) :
    Partrec₂ fun p t => (movesFromRecordsOfProgram E p t).map fun d : ℤˣ => (d : ℤ) := by
  -- one more record and its label
  have hstep : Partrec₂ fun (a : Nat.Partrec.Code × ℕ+) (yl : ℕ × List (ℕ × ℕ)) =>
      (E a.1 yl.1.succPNat).bind fun q => (a.1.eval q).map fun x => yl.2 ++ [((q : ℕ), x)] := by
    refine Partrec.bind ?_ ?_
    · exact hE.comp (Computable.fst.comp Computable.fst)
        (primrec_succPNat.to_comp.comp (Computable.fst.comp Computable.snd))
    · refine Partrec.map ?_ ?_
      · exact Nat.Partrec.Code.eval_part.comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (primrec_pnat_val.to_comp.comp Computable.snd)
      · exact (Primrec.list_concat.comp₂
          (Primrec.snd.comp₂ (Primrec.snd.comp₂ (Primrec.fst.comp₂ Primrec₂.left)))
          (Primrec₂.pair.comp₂ (primrec_pnat_val.comp₂ (Primrec.snd.comp₂ Primrec₂.left))
            Primrec₂.right)).to_comp
  -- the first `t` records, one start after another
  have hrec : ∀ (p : Nat.Partrec.Code) (t : ℕ), recordsOfProgram E p t =
      t.rec (Part.some []) fun y IH => IH.bind fun l => (E p y.succPNat).bind fun q =>
        (p.eval q).map fun x => l ++ [((q : ℕ), x)] := by
    intro p t
    induction t with
    | zero => rfl
    | succ t ih => rw [recordsOfProgram, ih]
  have hrecords : Partrec fun a : Nat.Partrec.Code × ℕ+ => recordsOfProgram E a.1 a.2 :=
    (Partrec.nat_rec (primrec_pnat_val.to_comp.comp Computable.snd) (Partrec.const' _)
      hstep).of_eq fun a => (hrec a.1 a.2).symm
  -- and the move from them
  have hmove : Primrec₂ fun (a : Nat.Partrec.Code × ℕ+) (l : List (ℕ × ℕ)) =>
      ((recordsMove l a.2 : ℤˣ) : ℤ) :=
    primrec_recordsMove.comp₂ Primrec₂.right (primrec_pnat_val.comp₂
      (Primrec.snd.comp₂ Primrec₂.left))
  refine (Partrec.map hrecords hmove.to_comp).of_eq fun a => ?_
  simp only [movesFromRecordsOfProgram, Part.map_map, Function.comp_def]

/-- A program for an algorithm that is given a program and a time (the proof of Theorem 18(b)): `E`
is partial recursive, so some program `e` computes it, on the code of the pair `(p, t)`
(`Nat.Partrec.Code.exists_code`). -/
theorem exists_program_of_partrec₂ {E : Nat.Partrec.Code → ℕ+ →. ℤ} (hE : Partrec₂ E) :
    ∃ e : Nat.Partrec.Code, ∀ p t,
      e.eval (Encodable.encode (p, t)) = (E p t).map Encodable.encode := by
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.1 hE
  refine ⟨e, fun p t => ?_⟩
  rw [he]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some]

/-- Computability bookkeeping: `W(n)` is primitive recursive. -/
theorem primrec_sixBlocksNat : Primrec sixBlocksNat := by
  unfold sixBlocksNat
  refine Primrec.ite ?_ (Primrec.nat_add.comp Primrec.id (Primrec.const 5)) ?_
  · exact Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 6)) (Primrec.const 1)
  · refine Primrec.ite ?_ (Primrec.nat_sub.comp Primrec.id (Primrec.const 5)) Primrec.id
    exact PrimrecPred.and
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 6)) (Primrec.const 0))
      (Primrec.nat_le.comp (Primrec.const 6) Primrec.id)

/-- Computability bookkeeping: `W_B(n)`, as a function of `j` (with `B = 6j`) and `n`, is primitive
recursive. -/
theorem primrec_sixBlocksThenPairsNat : Primrec₂ sixBlocksThenPairsNat := by
  unfold sixBlocksThenPairsNat
  have hB : Primrec fun x : ℕ × ℕ => 6 * x.1 := Primrec.nat_mul.comp (Primrec.const 6) Primrec.fst
  refine Primrec.ite (Primrec.nat_le.comp Primrec.snd hB) (primrec_sixBlocksNat.comp Primrec.snd)
    (Primrec.ite ?_ (Primrec.succ.comp Primrec.snd) (Primrec.pred.comp Primrec.snd))
  exact Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_sub.comp Primrec.snd hB)
    (Primrec.const 2)) (Primrec.const 1)

/-- The formal reading of Theorem 18(b): "Programs of members of `ℐ` exist, since the proof's `W`
is computable": a program computes `W` (`W(n)` is primitive recursive), and `W ∈ ℐ`
(`sixBlocks_mem`). -/
theorem exists_program_sixBlocks :
    ∃ p : Nat.Partrec.Code, ∀ n : ℕ+, p.eval n = Part.some (sixBlocks n : ℕ) := by
  obtain ⟨p, hp⟩ :=
    Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 primrec_sixBlocksNat.to_comp.partrec)
  exact ⟨p, fun n => by rw [hp, sixBlocks_coe]; rfl⟩

/-- The least fuel `s ≤ n` with which the program `e`, run on the program `p` and the time `4`,
returns `-1`, found by a bounded search (`n + 1` if there is none). -/
def leastFuel (e p : Nat.Partrec.Code) (n : ℕ) : ℕ :=
  (List.range (n + 1)).findIdx fun s => decide (Nat.Partrec.Code.evaln s e
    (Encodable.encode (p, (4 : ℕ+))) = some (Encodable.encode (-1 : ℤ)))

/-- The algorithm `F` of the proof of Theorem 18(b), for a program `e` of the algorithm `E`: to find
the label of the cell `n`, it simulates the first `n` steps of `E` on the program `p` and the time
`4`, as `Nat.Partrec.Code.evaln` with fuel `n`. If `E` has not yet returned `-1`, it returns `W(n)`;
if it has, after `s ≤ n` steps, `s` the least fuel that shows it (`leastFuel`), it returns `W_B(n)`
for the first block end `B = 6⌈s/6⌉ ≥ s`. -/
def simulation (e p : Nat.Partrec.Code) (n : ℕ) : ℕ :=
  if Nat.Partrec.Code.evaln n e (Encodable.encode (p, (4 : ℕ+))) =
      some (Encodable.encode (-1 : ℤ)) then
    sixBlocksThenPairsNat ((leastFuel e p n + 5) / 6) n
  else sixBlocksNat n

/-- Computability bookkeeping: the simulation is primitive recursive, through
`Nat.Partrec.Code.primrec_evaln`, so it is an algorithm, and the recursion theorem applies to it. -/
theorem primrec_simulation (e : Nat.Partrec.Code) : Primrec₂ (simulation e) := by
  -- `e` run on the program `p` and the time `4`, with a given fuel
  have hsim : Primrec₂ fun (x : Nat.Partrec.Code × ℕ) (s : ℕ) =>
      Nat.Partrec.Code.evaln s e (Encodable.encode (x.1, (4 : ℕ+))) :=
    Nat.Partrec.Code.primrec_evaln.comp₂
      (Primrec₂.pair.comp₂ (Primrec₂.pair.comp₂ Primrec₂.right (Primrec₂.const e))
        (Primrec.encode.comp₂ (Primrec₂.pair.comp₂ (Primrec.fst.comp₂ Primrec₂.left)
          (Primrec₂.const (4 : ℕ+)))))
  have hret : PrimrecRel fun (x : Nat.Partrec.Code × ℕ) (s : ℕ) =>
      Nat.Partrec.Code.evaln s e (Encodable.encode (x.1, (4 : ℕ+))) =
        some (Encodable.encode (-1 : ℤ)) :=
    Primrec.eq.comp₂ hsim (Primrec₂.const _)
  have hleast : Primrec fun x : Nat.Partrec.Code × ℕ => leastFuel e x.1 x.2 :=
    Primrec.list_findIdx (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
      (PrimrecRel.decide hret)
  unfold simulation
  exact Primrec.ite (hret.comp Primrec.id Primrec.snd)
    (primrec_sixBlocksThenPairsNat.comp (Primrec.nat_div.comp
      (Primrec.nat_add.comp hleast (Primrec.const 5)) (Primrec.const 6)) Primrec.snd)
    (primrec_sixBlocksNat.comp Primrec.snd)

/-- The simulation when `E`, given `p` and the time `4`, never returns `-1`: then `F` returns `W(n)`
for every `n`. -/
theorem simulation_of_forall_ne {e p : Nat.Partrec.Code}
    (h : ∀ s, Nat.Partrec.Code.evaln s e (Encodable.encode (p, (4 : ℕ+))) ≠
      some (Encodable.encode (-1 : ℤ))) (n : ℕ) :
    simulation e p n = sixBlocksNat n := by
  rw [simulation, ite_eq_right (h n)]

/-- The simulation when `E`, given `p` and the time `4`, returns `-1` with the least fuel `s`: then
`F` returns `W_B(n)` for every `n`, with `B = 6⌈s/6⌉ ≥ s`. For `n < s`, `E` has not yet returned
`-1`, and `F` returns `W(n)`, which equals `W_B(n)` since `n < s ≤ B`. For `n ≥ s`, `E` has returned
it: the fuel `n` shows `-1` too (`Nat.Partrec.Code.evaln_mono`), the least fuel is `s`, and `F`
returns `W_B(n)`. -/
theorem simulation_of_least {e p : Nat.Partrec.Code} {s : ℕ}
    (hs : Nat.Partrec.Code.evaln s e (Encodable.encode (p, (4 : ℕ+))) =
      some (Encodable.encode (-1 : ℤ)))
    (hmin : ∀ k < s, Nat.Partrec.Code.evaln k e (Encodable.encode (p, (4 : ℕ+))) ≠
      some (Encodable.encode (-1 : ℤ))) (n : ℕ) :
    simulation e p n = sixBlocksThenPairsNat ((s + 5) / 6) n := by
  by_cases hn : s ≤ n
  · have hev : Nat.Partrec.Code.evaln n e (Encodable.encode (p, (4 : ℕ+))) =
        some (Encodable.encode (-1 : ℤ)) := Nat.Partrec.Code.evaln_mono hn hs
    have hleast : leastFuel e p n = s :=
      findIdx_range_eq (by omega) (decide_eq_true hs) fun k hk => decide_eq_false (hmin k hk)
    rw [simulation, ite_eq_left hev, hleast]
  · rw [simulation, ite_eq_right (hmin n (by omega)), sixBlocksThenPairsNat,
      ite_eq_left (show n ≤ 6 * ((s + 5) / 6) by omega)]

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

Proof, as in the paper. The plan's reduction holds for algorithms given a program: from an
algorithm that chooses records, the algorithm that runs it on the starts `y = 1, …, t` and runs the
program on each record chooses the moves (`movesFromRecordsOfProgram`,
`partrec_movesFromRecordsOfProgram`), so it suffices to show that the moves cannot be chosen.
Suppose that an algorithm `E` chooses them, and let `e` be a program for it
(`exists_program_of_partrec₂`). To find the label of the cell `n`, the algorithm `F` (`simulation`)
simulates the first `n` steps of `E` on a program `p` and the time `4`, as `e` run with fuel `n`;
if `E` has not yet returned `-1`, it returns `W(n)`; if it has, after `s ≤ n` steps, `s` the least
fuel that shows it, it returns `W_B(n)` for the first block end `B ≥ s`. `F` is computable
(`primrec_simulation`), so Kleene's recursion theorem (`Nat.Partrec.Code.fixed_point₂`) gives a
program `p` that computes `n ↦ F(p, n)`. If `E`, given `p` and the time `4`, never returns `-1`,
then `p` computes `W` (`simulation_of_forall_ne`), where the fourth move is `-1`, so `E` returns
`-1` on `p`, and some fuel shows it (`Nat.Partrec.Code.evaln_complete`): a contradiction.
Otherwise `E` returns `-1` after `s` steps, with `s` the least fuel, and then `p` computes `W_B`
(`simulation_of_least`), since for `n < s` it returns `W(n) = W_B(n)` (`n < s ≤ B`), and for
`n ≥ s` it returns `W_B(n)`. So `E` chose `-1` on a program for `W_B`
(`Nat.Partrec.Code.evaln_sound`), where the fourth move is `+1`, again a contradiction.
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
  -- the plan's reduction, for algorithms given a program: choosing a record chain also gives the
  -- moves of a walk along one, and we only have to show that these moves cannot be chosen
  suffices hmoves : ¬ ∃ E : Nat.Partrec.Code → ℕ+ →. ℤˣ,
      (Partrec₂ fun p t => (E p t).map fun d : ℤˣ => (d : ℤ)) ∧
      ∀ c ∈ heightOneOrFiveInvolutions, ∀ p : Nat.Partrec.Code,
        (∀ n : ℕ+, p.eval n = Part.some (c n : ℕ)) →
          ∃ m, IsRecordChain c m ∧ ∀ t : ℕ+, E p t = Part.some (chainMove c m t) by
    refine ⟨fun ⟨E, hE, hEc⟩ => hmoves ⟨movesFromRecordsOfProgram E,
      partrec_movesFromRecordsOfProgram hE, fun c hc p hp => ?_⟩, hmoves⟩
    obtain ⟨m, hm, hEm⟩ := hEc c hc p hp
    exact ⟨m, hm, fun t => by
      rw [movesFromRecordsOfProgram, recordsOfProgram_eq hp hEm, Part.map_some,
        chainMove_eq_recordsMove hm]⟩
  rintro ⟨E, hE, hEc⟩
  -- a program `e` for `E`, and the program `p` that the recursion theorem provides for `F`
  obtain ⟨e, he⟩ := exists_program_of_partrec₂ hE
  obtain ⟨p, hp⟩ := Nat.Partrec.Code.fixed_point₂ (primrec_simulation e).to_comp.partrec₂
  -- if `p` computes a member `c` of `ℐ`, then `e`, given `p` and the time `4`, returns the fourth
  -- move of a walk along a record chain of `c`
  have hfourth : ∀ c ∈ heightOneOrFiveInvolutions, (∀ n : ℕ+, simulation e p n = c n) →
      ∃ m, IsRecordChain c m ∧ e.eval (Encodable.encode (p, (4 : ℕ+))) =
        Part.some (Encodable.encode ((chainMove c m (4 : ℕ+) : ℤˣ) : ℤ)) := by
    intro c hc hsim
    obtain ⟨m, hm, hEm⟩ := hEc c hc p fun n => by
      rw [hp]
      exact congrArg Part.some (hsim n)
    refine ⟨m, hm, ?_⟩
    rw [he, hEm 4, Part.map_some, Part.map_some]
  by_cases hnever : ∀ s, Nat.Partrec.Code.evaln s e (Encodable.encode (p, (4 : ℕ+))) ≠
      some (Encodable.encode (-1 : ℤ))
  · -- `E`, given `p` and the time `4`, never returns `-1`: then `p` computes `W`, where the
    -- fourth move is `-1`
    obtain ⟨m, hm, heval⟩ := hfourth _ sixBlocks_mem
      fun n => by rw [sixBlocks_coe, simulation_of_forall_ne hnever]
    have h4 : chainMove sixBlocks m (4 : ℕ+) = -1 := (first_moves_sixBlocks hm).2.2.2
    -- so `E` returns `-1` on `p`, and some fuel shows it: a contradiction
    have hmem : Encodable.encode (-1 : ℤ) ∈ e.eval (Encodable.encode (p, (4 : ℕ+))) := by
      rw [heval, h4]
      exact Part.mem_some _
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    exact hnever k hk
  · -- otherwise `E` returns `-1` after `s` steps, `s` the least fuel, and then `p` computes `W_B`
    have hex : ∃ s, Nat.Partrec.Code.evaln s e (Encodable.encode (p, (4 : ℕ+))) =
        some (Encodable.encode (-1 : ℤ)) := by
      push Not at hnever
      exact hnever
    classical
    have hs := Nat.find_spec hex
    have hs1 : 1 ≤ Nat.find hex := by
      have := Nat.Partrec.Code.evaln_bound hs
      omega
    obtain ⟨m, hm, heval⟩ := hfourth _ (sixBlocksThenPairs_mem ((Nat.find hex + 5) / 6))
      fun n => by
        rw [sixBlocksThenPairs_coe, simulation_of_least hs fun k hk => Nat.find_min hex hk]
    -- so `E` chose `-1` on a program for `W_B`, where the fourth move is `+1`: again a
    -- contradiction
    have h4 : chainMove (sixBlocksThenPairs ((Nat.find hex + 5) / 6)) m (4 : ℕ+) = 1 :=
      (first_moves_sixBlocksThenPairs (by omega) hm).2.2.2
    have hmem := Nat.Partrec.Code.evaln_sound hs
    rw [heval, h4, Part.mem_some_iff] at hmem
    have := Encodable.encode_injective hmem
    simp at this

/-! ## Proposition 19: one number is enough -/

/-- The first paragraph of the proof of Proposition 19: every permutation without an identity tail
has a right number. It has infinitely many jump records, all of positive height (Lemma 6). If their
heights are unbounded, `k = 0` is right for it. Otherwise they are bounded by some `K`, so they take
at most `K` values: the jump records lie in the sets of the jump records of height `1, …, K`, and at
least one of these is infinite; its height `k` is right. -/
theorem exists_isRightNumber (c : Equiv.Perm ℕ+) (hc : ¬ HasIdentityTail c) :
    ∃ k, IsRightNumber c k := by
  by_cases hub : ∀ B : ℤ, ∃ m, IsJumpRecord c m ∧ B < height c m
  · exact ⟨0, Or.inl ⟨rfl, hub⟩⟩
  -- the heights are bounded by some `K`
  push Not at hub
  obtain ⟨K, hK⟩ := hub
  -- so the jump records lie in the sets of the jump records of height `k`, `1 ≤ k ≤ K`
  have hsub : {m | IsJumpRecord c m} ⊆
      ⋃ k ∈ Finset.Icc 1 K.toNat, {m | IsJumpRecord c m ∧ height c m = (k : ℤ)} := by
    intro m hm
    have h1 := (jump_records c).1 m hm
    have h2 := hK m hm
    exact Set.mem_iUnion₂.mpr ⟨(height c m).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hm,
      by omega⟩
  -- one of them is infinite, since there are infinitely many jump records (Lemma 6)
  by_contra hno
  apply (jump_records c).2 hc
  refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun k hk => ?_) hsub
  by_contra hinf
  exact hno ⟨k, Or.inr ⟨(Finset.mem_Icc.mp hk).1, hinf⟩⟩

/-- The proof of Proposition 19, when `k ≥ 1` is right: "One exists, because infinitely many jump
records have height `k`". At or beyond every cell `L` lies a jump record of height `k`. -/
theorem exists_isJumpRecord_height_eq {c : Equiv.Perm ℕ+} {k : ℕ}
    (hk : {m | IsJumpRecord c m ∧ height c m = k}.Infinite) (L : ℕ) :
    ∃ q : ℕ+, IsJumpRecord c q ∧ height c q = k ∧ L ≤ (q : ℕ) := by
  by_contra hno
  push Not at hno
  exact hk ((Set.Finite.preimage (f := ((↑) : ℕ+ → ℕ))
    (fun a _ b _ hab => PNat.coe_injective hab) (Set.finite_lt_nat L)).subset
      fun q hq => hno q hq.1 hq.2)

/-- The proof of Proposition 19, when `k = 0` is right: "One exists, because the heights are
unbounded. So some jump record has a greater height than `a_{y-1}` and than every jump record before
the cell `m_{y-1} + 2`, and this record lies at or after that cell." The jump records before the
cell `L` are finitely many, so their heights are bounded; a jump record higher than `a` and than
that bound exists, since the heights are unbounded, and it lies at or beyond `L`, being higher than
every jump record before it. -/
theorem exists_isJumpRecord_height_ge {c : Equiv.Perm ℕ+}
    (hub : ∀ B : ℤ, ∃ m, IsJumpRecord c m ∧ B < height c m) (L : ℕ) (a : ℤ) :
    ∃ q : ℕ+, IsJumpRecord c q ∧ a ≤ height c q ∧ L ≤ (q : ℕ) := by
  -- the jump records before the cell `L` are finitely many, so their heights are at most some `H`
  have hfin : {q : ℕ+ | IsJumpRecord c q ∧ (q : ℕ) < L}.Finite :=
    (Set.Finite.preimage (f := ((↑) : ℕ+ → ℕ)) (fun x _ y _ hxy => PNat.coe_injective hxy)
      (Set.finite_lt_nat L)).subset fun q hq => hq.2
  obtain ⟨H, hH⟩ := (hfin.image (height c)).bddAbove
  -- a jump record higher than `a` and than `H` exists, since the heights are unbounded
  obtain ⟨q, hq, hlt⟩ := hub (max a H)
  refine ⟨q, hq, by omega, ?_⟩
  -- it lies at or after the cell `L`, being higher than every jump record before it
  by_contra hqL
  have := hH ⟨q, ⟨hq, by omega⟩, rfl⟩
  omega

/-- The condition of the proof of Proposition 19 on the record `m_y`, given the previous record and
its height, `prev = (m_{y-1}, a_{y-1})`, with `m_0 := 0` and `a_0 := 1`: a jump record
`q ≥ m_{y-1} + 2` of height `k` if `k ≥ 1`, and of height at least `a_{y-1}` if `k = 0`. -/
def IsNextRightRecord (c : Equiv.Perm ℕ+) (k : ℕ) (prev : ℕ × ℕ) (q : ℕ) : Prop :=
  prev.1 + 2 ≤ q ∧ IsJumpRecord c q.toPNat' ∧
    if k = 0 then (prev.2 : ℤ) ≤ height c q.toPNat' else height c q.toPNat' = k

/-- The records `(m_y, a_y)` that the proof of Proposition 19 chooses, given `k`, with
`(m_0, a_0) := (0, 1)`: `m_y` is the first cell with the condition `IsNextRightRecord` (`sInf`, as
`recordCell` takes the record walk's records), and `a_y` is its height. -/
noncomputable def rightRecord (c : Equiv.Perm ℕ+) (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | y + 1 => (sInf {q | IsNextRightRecord c k (rightRecord c k y) q},
      (height c (sInf {q | IsNextRightRecord c k (rightRecord c k y) q}).toPNat').toNat)

/-- The records `m_1, m_2, …` that the proof of Proposition 19 chooses, given `k`, as a sequence of
cells: a record chain when `k` is right (`rightChain_isRecordChain`). -/
noncomputable def rightChain (c : Equiv.Perm ℕ+) (k : ℕ) (y : ℕ+) : ℕ+ :=
  (rightRecord c k y).1.toPNat'

/-- The record `m_y` exists, for `k` right: some cell has the condition, for `k ≥ 1` a jump record
of height `k` beyond `m_{y-1} + 2` (`exists_isJumpRecord_height_eq`), and for `k = 0` one of height
at least `a_{y-1}` (`exists_isJumpRecord_height_ge`). -/
theorem exists_isNextRightRecord {c : Equiv.Perm ℕ+} {k : ℕ} (hk : IsRightNumber c k)
    (prev : ℕ × ℕ) : ∃ q, IsNextRightRecord c k prev q := by
  rcases hk with ⟨rfl, hub⟩ | ⟨hk1, hinf⟩
  · obtain ⟨q, hq, hh, hL⟩ := exists_isJumpRecord_height_ge hub (prev.1 + 2) prev.2
    refine ⟨q, hL, ?_, ?_⟩
    · rwa [PNat.coe_toPNat']
    · rw [PNat.coe_toPNat', ite_eq_left (show (0 : ℕ) = 0 from rfl)]
      exact hh
  · obtain ⟨q, hq, hh, hL⟩ := exists_isJumpRecord_height_eq hinf (prev.1 + 2)
    refine ⟨q, hL, ?_, ?_⟩
    · rwa [PNat.coe_toPNat']
    · rw [PNat.coe_toPNat', ite_eq_right (show k ≠ 0 by omega)]
      exact hh

/-- The record `m_{y+1}` is the first cell with the condition, which exists
(`exists_isNextRightRecord`): it has the condition, and no cell before it has. -/
theorem rightRecord_succ_spec {c : Equiv.Perm ℕ+} {k : ℕ} (hk : IsRightNumber c k) (y : ℕ) :
    IsNextRightRecord c k (rightRecord c k y) (rightRecord c k (y + 1)).1 ∧
      ∀ q < (rightRecord c k (y + 1)).1, ¬ IsNextRightRecord c k (rightRecord c k y) q :=
  ⟨Nat.sInf_mem (exists_isNextRightRecord hk _), fun _ hq => Nat.notMem_of_lt_sInf hq⟩

/-- The height `a_y` of the record `m_y`, `y ≥ 1`, is `rightRecord`'s second component, exactly,
since a jump record has positive height (Lemma 6). -/
theorem rightRecord_snd {c : Equiv.Perm ℕ+} {k : ℕ} (hk : IsRightNumber c k) {y : ℕ}
    (hy : 1 ≤ y) : ((rightRecord c k y).2 : ℤ) = height c (rightRecord c k y).1.toPNat' := by
  obtain ⟨y, rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
  have hpos := (jump_records c).1 _ (rightRecord_succ_spec hk y).1.2.1
  have h2 : (rightRecord c k (y + 1)).2 = (height c (rightRecord c k (y + 1)).1.toPNat').toNat :=
    rfl
  rw [h2]
  omega

/-- The chosen records read as cells: `m_y` for every `y`, `m_0 = 0` included, since `m_y ≥ 2` for
`y ≥ 1`, so `toPNat'` is exact. -/
theorem chainCell_rightChain {c : Equiv.Perm ℕ+} {k : ℕ} (hk : IsRightNumber c k) (y : ℕ) :
    chainCell (rightChain c k) y = (rightRecord c k y).1 := by
  rcases y with _ | y
  · rfl
  · have h2 := (rightRecord_succ_spec hk y).1.1
    rw [chainCell, ite_eq_right (show y + 1 ≠ 0 by omega)]
    show ((rightRecord c k ((y + 1).toPNat' : ℕ)).1.toPNat' : ℕ) = _
    rw [PNat.toPNat'_coe (show 0 < y + 1 by omega),
      PNat.toPNat'_coe (show 0 < (rightRecord c k (y + 1)).1 by omega)]

/-- The proof of Proposition 19: "Either way the records form a record chain". Each record is a
jump record `m_y ≥ m_{y-1} + 2`, by the choice. If `k ≥ 1`, the chosen records all have height `k`,
so their debts `δ̂_y = 2⌊(k + y)/2⌋` never decrease (Definition 8). If `k = 0`, each height `a_y` is
at least `a_{y-1}`, and, as in the proof of Lemma 9(i), heights that never decrease give debts that
never decrease (`chainDebt_le_of_height_le`). -/
theorem rightChain_isRecordChain {c : Equiv.Perm ℕ+} {k : ℕ} (hk : IsRightNumber c k) :
    IsRecordChain c (rightChain c k) := by
  have hspec := rightRecord_succ_spec hk
  have hcell := chainCell_rightChain hk
  have hsnd : ∀ y, 1 ≤ y → ((rightRecord c k y).2 : ℤ) = height c (rightRecord c k y).1.toPNat' :=
    fun y hy => rightRecord_snd hk hy
  -- the record of the start `y ≥ 1`, and its height `a_y`
  have hm : ∀ y, 1 ≤ y → rightChain c k y.toPNat' = (rightRecord c k y).1.toPNat' :=
    fun y hy => by rw [rightChain, PNat.toPNat'_coe (show 0 < y by omega)]
  -- each record is a jump record
  have hjr : ∀ y : ℕ+, IsJumpRecord c (rightChain c k y) := fun y => by
    obtain ⟨y', hy'⟩ : ∃ y', (y : ℕ) = y' + 1 := ⟨(y : ℕ) - 1, by have := y.pos; omega⟩
    rw [rightChain, hy']
    exact (hspec y').1.2.1
  refine ⟨hjr, fun y hy => ⟨?_, ?_⟩⟩
  · -- `m_y ≥ m_{y-1} + 2`
    obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
    rw [hcell, hcell, Nat.add_sub_cancel]
    exact (hspec y').1.1
  · -- the debts never decrease
    rcases hk with ⟨rfl, hub⟩ | ⟨hk1, hinf⟩
    · -- `k = 0`: the heights never decrease, so the debts never decrease
      refine chainDebt_le_of_height_le c _ ((jump_records c).1 _ (hjr 1)).le (fun y hy => ?_) y hy
      have h := (hspec y).1.2.2
      rw [ite_eq_left (show (0 : ℕ) = 0 from rfl)] at h
      rw [hm y hy, hm (y + 1) (by omega), ← hsnd y hy, ← hsnd (y + 1) (by omega)]
      rw [← hsnd (y + 1) (by omega)] at h
      exact h
    · -- `k ≥ 1`: the chosen records all have height `k`, so `δ̂_y = 2⌊(k + y)/2⌋`
      have hdebt : ∀ y, 1 ≤ y → chainDebt c (rightChain c k) y = 2 * ((k + y) / 2) := by
        intro y hy
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        have h := (hspec y').1.2.2
        rw [ite_eq_right (show k ≠ 0 by omega)] at h
        rw [chainDebt_of_ne_zero c _ (show y' + 1 ≠ 0 by omega), hm (y' + 1) (by omega), h]
        omega
      rcases Nat.lt_or_ge y 2 with hy2 | hy2
      · obtain rfl : y = 1 := by omega
        rw [hdebt 1 le_rfl]
        simp [chainDebt]
      · rw [hdebt y hy, hdebt (y - 1) (by omega)]
        omega

/-- The check of the algorithm of Proposition 19 at the cell `q`, read from a list `ℓ` of labels,
given the previous record and its height `prev`: `q ≥ m_{y-1} + 2`, `q` is a jump record, and its
height is `k` (`k ≥ 1`) or at least `a_{y-1}` (`k = 0`). -/
def rightCheckAt (k : ℕ) (ℓ : List ℕ+) (prev : ℕ × ℕ) (q : ℕ) : Bool :=
  decide (prev.1 + 2 ≤ q) && isJumpRecordAt ℓ q &&
    if k = 0 then decide (prev.2 ≤ heightAt ℓ q) else decide (heightAt ℓ q = k)

/-- One round of the algorithm of Proposition 19 on a list `ℓ` of labels: from the previous record
and its height, it goes through the cells `q` of the list one after another, reading the labels of
the cells `1, …, q`, and takes the first that passes the check, with its height; `none`, a request
for more labels, if no cell of the list passes. -/
def nextRightRecordAt (k : ℕ) (ℓ : List ℕ+) (prev : ℕ × ℕ) : Option (ℕ × ℕ) :=
  let i := (List.range ℓ.length).findIdx fun i => rightCheckAt k ℓ prev (i + 1)
  if i < ℓ.length then some (i + 1, heightAt ℓ (i + 1)) else none

/-- The records `(m_y, a_y)` that the algorithm of Proposition 19 finds in a list `ℓ` of labels:
`y` rounds of `nextRightRecordAt`, from `(m_0, a_0) := (0, 1)`; `none` while the list is too
short. -/
def rightRecordAt (k : ℕ) (ℓ : List ℕ+) : ℕ → Option (ℕ × ℕ)
  | 0 => some (0, 1)
  | y + 1 => (rightRecordAt k ℓ y).bind (nextRightRecordAt k ℓ)

/-- The algorithm of the proof of Proposition 19, a rule (Definition 16) from `(k, y)` to cells: it
puts `m_0 := 0`, chooses `m_1, m_2, …, m_y` in turn, and answers `m_y`; `none`, a request for more
labels, while the list is too short. -/
def oneNumberRule (ky : ℕ × ℕ+) (ℓ : List ℕ+) : Option ℕ+ :=
  (rightRecordAt ky.1 ℓ ky.2).map fun r => r.1.toPNat'

/-- The check of the algorithm of Proposition 19, read from the labels of the first `N` cells at a
cell `1 ≤ q ≤ N`, is the condition on the next record: the labels of the cells `1, …, q` give
`M_{q-1}`, whether `q` is a jump record (`isJumpRecordAt_labels`), and its height
(`heightAt_labels`), positive at a jump record (Lemma 6). -/
theorem rightCheckAt_labels (c : Equiv.Perm ℕ+) (k : ℕ) (prev : ℕ × ℕ) {N q : ℕ} (hq1 : 1 ≤ q)
    (hqN : q ≤ N) : rightCheckAt k (labels c N) prev q = true ↔ IsNextRightRecord c k prev q := by
  rw [rightCheckAt, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff,
    isJumpRecordAt_labels c hq1 hqN, IsNextRightRecord, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hj => ?_
  have hpos := (jump_records c).1 _ hj
  rw [heightAt_labels c hq1 hqN]
  split_ifs <;> rw [decide_eq_true_iff] <;> omega

/-- A round of the algorithm of Proposition 19 on the labels of the first `N` cells, from the
previous record and height `prev`: if the first cell with the condition, `q₀`, is one of these
cells, the round finds it, with its height; otherwise no cell of the list passes the check, and the
round asks for more labels. -/
theorem nextRightRecordAt_labels {c : Equiv.Perm ℕ+} {k : ℕ} (hk : IsRightNumber c k)
    (prev : ℕ × ℕ) (N : ℕ) :
    nextRightRecordAt k (labels c N) prev =
      if sInf {q | IsNextRightRecord c k prev q} ≤ N then
        some (sInf {q | IsNextRightRecord c k prev q},
          (height c (sInf {q | IsNextRightRecord c k prev q}).toPNat').toNat)
      else none := by
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = sInf {q | IsNextRightRecord c k prev q} := ⟨_, rfl⟩
  rw [← hq₀]
  have hmem : IsNextRightRecord c k prev q₀ := by
    rw [hq₀]
    exact Nat.sInf_mem (exists_isNextRightRecord hk prev)
  have hmin : ∀ q < q₀, ¬ IsNextRightRecord c k prev q := fun q hq =>
    Nat.notMem_of_lt_sInf (by rw [← hq₀]; exact hq)
  have hq₀1 : 1 ≤ q₀ := by have := hmem.1; omega
  unfold nextRightRecordAt
  dsimp only
  rw [length_labels]
  by_cases hq₀N : q₀ ≤ N
  · -- the round finds `q₀`
    have hidx : (List.range N).findIdx (fun i => rightCheckAt k (labels c N) prev (i + 1)) =
        q₀ - 1 :=
      findIdx_range_eq (by omega)
        ((rightCheckAt_labels c k prev (by omega) (by omega)).mpr
          (by rw [Nat.sub_add_cancel hq₀1]; exact hmem))
        fun j hj => Bool.eq_false_iff.mpr fun h =>
          hmin (j + 1) (by omega) ((rightCheckAt_labels c k prev (by omega) (by omega)).mp h)
    rw [hidx, ite_eq_left (show q₀ - 1 < N by omega), ite_eq_left hq₀N, Nat.sub_add_cancel hq₀1,
      heightAt_labels c hq₀1 hq₀N]
  · -- no cell of the list passes the check
    have hidx : (List.range N).findIdx (fun i => rightCheckAt k (labels c N) prev (i + 1)) = N :=
      findIdx_range_of_forall fun j hj => Bool.eq_false_iff.mpr fun h =>
        hmin (j + 1) (by omega) ((rightCheckAt_labels c k prev (by omega) (by omega)).mp h)
    rw [hidx, ite_eq_right (lt_irrefl N), ite_eq_right hq₀N]

/-- The records that the algorithm of Proposition 19 finds in the labels of the first `N` cells:
`(m_y, a_y)` once the list reaches the cell `m_y`, and nothing before (one round at a time,
`nextRightRecordAt_labels`; the records increase). -/
theorem rightRecordAt_labels {c : Equiv.Perm ℕ+} {k : ℕ} (hk : IsRightNumber c k) (N y : ℕ) :
    rightRecordAt k (labels c N) y =
      if (rightRecord c k y).1 ≤ N then some (rightRecord c k y) else none := by
  induction y with
  | zero => simp [rightRecordAt, rightRecord]
  | succ y ih =>
    have hlt := (rightRecord_succ_spec hk y).1.1
    rw [rightRecordAt, ih]
    by_cases hy : (rightRecord c k y).1 ≤ N
    · rw [ite_eq_left hy, Option.bind_some, nextRightRecordAt_labels hk]
      rfl
    · rw [ite_eq_right hy, Option.bind_none,
        ite_eq_right (show ¬ (rightRecord c k (y + 1)).1 ≤ N by omega)]

/-- The algorithm of Proposition 19 on the labels of the first `N` cells: it answers `m_y` once the
list reaches the cell `m_y`, and asks for more labels before. -/
theorem oneNumberRule_labels {c : Equiv.Perm ℕ+} {k : ℕ} (hk : IsRightNumber c k) (y : ℕ+)
    (N : ℕ) : oneNumberRule (k, y) (labels c N) =
      if (rightRecord c k y).1 ≤ N then some (rightChain c k y) else none := by
  rw [oneNumberRule]
  dsimp only
  rw [rightRecordAt_labels hk]
  split_ifs <;> rfl

/-- The algorithm of Proposition 19 chooses the chain `rightChain c k`: its answer for `(k, y)` is
`m_y`, its value on the labels of the first `m_y` cells, the shortest list on which it answers
(`answer_eq_some_of_sound`). -/
theorem answer_oneNumberRule {c : Equiv.Perm ℕ+} {k : ℕ} (hk : IsRightNumber c k) (y : ℕ+) :
    answer oneNumberRule c (k, y) = some (rightChain c k y) := by
  refine answer_eq_some_of_sound ⟨(rightRecord c k y).1, ?_⟩ fun N w hw => ?_
  · rw [oneNumberRule_labels hk, ite_eq_left le_rfl]
    rfl
  · rw [oneNumberRule_labels hk] at hw
    split_ifs at hw
    exact (Option.some.inj hw).symm

/-- Computability bookkeeping: the check of the algorithm of Proposition 19 is primitive
recursive. -/
theorem primrec_rightCheckAt :
    Primrec fun x : (ℕ × List ℕ+) × (ℕ × ℕ) × ℕ => rightCheckAt x.1.1 x.1.2 x.2.1 x.2.2 := by
  have hq : Primrec fun x : (ℕ × List ℕ+) × (ℕ × ℕ) × ℕ => x.2.2 := Primrec.snd.comp Primrec.snd
  have hℓ : Primrec fun x : (ℕ × List ℕ+) × (ℕ × ℕ) × ℕ => x.1.2 := Primrec.snd.comp Primrec.fst
  have hh : Primrec fun x : (ℕ × List ℕ+) × (ℕ × ℕ) × ℕ => heightAt x.1.2 x.2.2 :=
    primrec_heightAt.comp hℓ hq
  unfold rightCheckAt
  refine Primrec.and.comp (Primrec.and.comp ?_ (primrec_isJumpRecordAt.comp hℓ hq)) ?_
  · exact PrimrecPred.decide (Primrec.nat_le.comp (Primrec.nat_add.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 2)) hq)
  · exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
      (PrimrecPred.decide
        (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) hh))
      (PrimrecPred.decide (Primrec.eq.comp hh (Primrec.fst.comp Primrec.fst)))

/-- Computability bookkeeping: a round of the algorithm of Proposition 19 is primitive recursive (a
bounded search over the cells of the list). -/
theorem primrec_nextRightRecordAt :
    Primrec₂ fun (a : ℕ × List ℕ+) (prev : ℕ × ℕ) => nextRightRecordAt a.1 a.2 prev := by
  have hlen : Primrec fun x : (ℕ × List ℕ+) × (ℕ × ℕ) => x.1.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)
  have hidx : Primrec fun x : (ℕ × List ℕ+) × (ℕ × ℕ) =>
      (List.range x.1.2.length).findIdx fun i => rightCheckAt x.1.1 x.1.2 x.2 (i + 1) :=
    Primrec.list_findIdx (Primrec.list_range.comp hlen)
      (primrec_rightCheckAt.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))))
  exact (Primrec.ite (Primrec.nat_lt.comp hidx hlen)
    (Primrec.option_some.comp (Primrec.pair (Primrec.succ.comp hidx)
      (primrec_heightAt.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp hidx))))
    (Primrec.const none)).of_eq fun _ => rfl

/-- Computability bookkeeping: the algorithm of the proof of Proposition 19 is computable, as the
proposition's "there is an algorithm" says. The proof does not write this: each round is a bounded
search over the cells of the list (`primrec_nextRightRecordAt`), and the algorithm runs `y` rounds
(`Primrec.nat_rec`). -/
theorem primrec_oneNumberRule : Primrec₂ oneNumberRule := by
  -- one more round, and `y` rounds
  have hstep : Primrec₂ fun (a : ℕ × List ℕ+) (yr : ℕ × Option (ℕ × ℕ)) =>
      yr.2.bind (nextRightRecordAt a.1 a.2) :=
    Primrec.option_bind (Primrec.snd.comp Primrec.snd)
      (primrec_nextRightRecordAt.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
  have hrec : Primrec₂ fun (a : ℕ × List ℕ+) (y : ℕ) =>
      y.rec (motive := fun _ => Option (ℕ × ℕ)) (some (0, 1))
        fun _ IH => IH.bind (nextRightRecordAt a.1 a.2) :=
    Primrec.nat_rec (Primrec.const (some (0, 1))) hstep
  have hrounds : ∀ (k : ℕ) (ℓ : List ℕ+) (y : ℕ), rightRecordAt k ℓ y =
      y.rec (motive := fun _ => Option (ℕ × ℕ)) (some (0, 1))
        fun _ IH => IH.bind (nextRightRecordAt k ℓ) := by
    intro k ℓ y
    induction y with
    | zero => rfl
    | succ y ih => rw [rightRecordAt, ih]
  exact (Primrec.option_map (hrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (primrec_pnat_val.comp (Primrec.snd.comp Primrec.fst)))
    (primrec_toPNat'.comp₂ (Primrec.fst.comp₂ Primrec₂.right))).of_eq fun x => by
      rw [oneNumberRule, hrounds]

/-- The proof of Proposition 19, "its moves are computed from the records and their heights
(Definition 8)": the reduction of Theorem 18's plan (`movesFromRecords`) applied to the algorithm of
the proposition, given `k` and a time `t`. -/
def oneNumberMovesRule (kt : ℕ × ℕ+) (ℓ : List ℕ+) : Option ℤˣ :=
  movesFromRecords (fun y => oneNumberRule (kt.1, y)) kt.2 ℓ

/-- The proof of Proposition 19: "its moves are computed from the records and their heights
(Definition 8)". Given `k` and a time `t`, `oneNumberMovesRule` chooses the move `d_t` of the walk
along the chain that the algorithm of the proposition chooses, for every `c` for which `k` is right
(`answer_movesFromRecords`). The statement of the proposition does not assert it. -/
theorem answer_oneNumberMovesRule {c : Equiv.Perm ℕ+} {k : ℕ} (hk : IsRightNumber c k)
    (t : ℕ+) : answer oneNumberMovesRule c (k, t) = some (chainMove c (rightChain c k) t) :=
  answer_movesFromRecords (rightChain_isRecordChain hk) (fun y => answer_oneNumberRule hk y) t

/-- For a fixed `k`, the rule `y ↦ oneNumberRule (k, y)` run on the initial segments of a list is
the algorithm of Proposition 19 run on them with the input `(k, y)`. -/
theorem answerWithin_oneNumberRule (k : ℕ) (y : ℕ+) (ℓ : List ℕ+) :
    answerWithin (fun y => oneNumberRule (k, y)) y ℓ = answerWithin oneNumberRule (k, y) ℓ := by
  unfold answerWithin
  rfl

/-- The records of Proposition 19's chain, found in a list of labels given `k`, one start after
another: the recursion that `Computable.nat_rec` computes. -/
theorem recordsWithin_oneNumberRule (k : ℕ) (ℓ : List ℕ+) (t : ℕ) :
    recordsWithin (fun y => oneNumberRule (k, y)) ℓ t =
      t.rec (motive := fun _ => Option (List (ℕ × ℕ))) (some []) fun r IH => IH.bind fun l =>
        (answerWithin oneNumberRule (k, r.succPNat) ℓ).bind (appendRecordAt ℓ l) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [recordsWithin, ih, answerWithin_oneNumberRule]

/-- Computability bookkeeping: the records of Proposition 19's chain, found in a list of labels
given `k`, are computable: the proposition's algorithm runs on the initial segments of the list
(`computable_answerWithin`), and the label of each record is read from the list
(`primrec_appendRecordAt`), one start after another (`Computable.nat_rec`). -/
theorem computable_recordsWithin_oneNumberRule :
    Computable fun a : (ℕ × ℕ+) × List ℕ+ =>
      recordsWithin (fun y => oneNumberRule (a.1.1, y)) a.2 a.1.2 := by
  have hans : Computable₂ (answerWithin oneNumberRule) :=
    computable_answerWithin primrec_oneNumberRule.to_comp
  -- the record of the start `r + 1`, found in the list `ℓ`, given `k`
  have hq : Computable fun x : ((ℕ × ℕ+) × List ℕ+) × (ℕ × Option (List (ℕ × ℕ))) =>
      answerWithin oneNumberRule (x.1.1.1, x.2.1.succPNat) x.1.2 :=
    hans.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
      (primrec_succPNat.to_comp.comp (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.fst)
  -- its label, appended to the records found before
  have happ : Computable₂ fun
      (y : (((ℕ × ℕ+) × List ℕ+) × (ℕ × Option (List (ℕ × ℕ)))) × List (ℕ × ℕ)) (q : ℕ+) =>
        appendRecordAt y.1.1.2 y.2 q :=
    (primrec_appendRecordAt.comp (Primrec.pair (Primrec.pair
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to_comp
  have hinner : Computable₂ fun (x : ((ℕ × ℕ+) × List ℕ+) × (ℕ × Option (List (ℕ × ℕ))))
      (l : List (ℕ × ℕ)) =>
        (answerWithin oneNumberRule (x.1.1.1, x.2.1.succPNat) x.1.2).bind
          (appendRecordAt x.1.2 l) :=
    Computable.option_bind (hq.comp Computable.fst) happ
  -- one more record and its label
  have hstep : Computable₂ fun (a : (ℕ × ℕ+) × List ℕ+) (rl : ℕ × Option (List (ℕ × ℕ))) =>
      rl.2.bind fun l => (answerWithin oneNumberRule (a.1.1, rl.1.succPNat) a.2).bind
        (appendRecordAt a.2 l) :=
    Computable.option_bind (Computable.snd.comp Computable.snd) hinner
  exact (Computable.nat_rec (primrec_pnat_val.to_comp.comp (Computable.snd.comp Computable.fst))
    (Computable.const (some [])) hstep).of_eq fun a =>
      (recordsWithin_oneNumberRule a.1.1 a.2 a.1.2).symm

/-- Computability bookkeeping: `oneNumberMovesRule` is an algorithm, so the moves are computed: the
records come from `computable_recordsWithin_oneNumberRule`, and the move from them is primitive
recursive (`primrec_recordsMove`). -/
theorem computable_oneNumberMovesRule :
    Computable₂ fun kt ℓ => (oneNumberMovesRule kt ℓ).map fun d : ℤˣ => (d : ℤ) := by
  have hmove : Computable₂ fun (a : (ℕ × ℕ+) × List ℕ+) (l : List (ℕ × ℕ)) =>
      ((recordsMove l a.1.2 : ℤˣ) : ℤ) :=
    (primrec_recordsMove.comp₂ Primrec₂.right (primrec_pnat_val.comp₂
      (Primrec.snd.comp₂ (Primrec.fst.comp₂ Primrec₂.left)))).to_comp
  refine (Computable.option_map computable_recordsWithin_oneNumberRule hmove).of_eq fun a => ?_
  simp only [oneNumberMovesRule, movesFromRecords, Option.map_map, Function.comp_def]

/-- The input of Lemma 17 along a history `h` of the walk along `m`: the pairs `(D_s, ρ_s)`,
`s = 1, …, t`, of the walk's displacements and the reports of `h`. -/
noncomputable def walkInput (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (h : List Bool) :
    List (ℤ × Bool) :=
  ((List.range h.length).map fun r => displacement (chainMove c m) (r + 1)).zip h

/-- Lemma 17's `S_t` on the input `walkInput` is the walk's consistent-start set along `h`. -/
theorem consistentStartsOfHistory_walkInput (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (h : List Bool) :
    consistentStartsOfHistory c (fun s => (walkInput c m h).unzip.1.getD (s - 1) 0)
        (walkInput c m h).unzip.2 =
      consistentStartsOfHistory c (displacement (chainMove c m)) h := by
  have hunzip : (walkInput c m h).unzip =
      ((List.range h.length).map fun r => displacement (chainMove c m) (r + 1), h) :=
    List.unzip_zip (by simp)
  rw [hunzip]
  dsimp only
  unfold consistentStartsOfHistory
  refine consistentStarts_congr fun s hs1 hst => ⟨?_, rfl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show s - 1 < h.length by
    omega), Option.map_some, Option.getD_some, Nat.sub_add_cancel hs1]

/-- The proof of Proposition 19: "Lemma 17 computes its guess". At a history `h` of length `t`, the
walk along any sequence `m` guesses exactly when the answer of Lemma 17's algorithm, given the
displacements and the reports `(D_s, ρ_s)`, `s = 1, …, t` (`walkInput`), is a single start `z`, and
it then guesses `z + D_t`; otherwise it makes the move `d_{t+1}`. Any algorithm with the property of
Lemma 17's statement serves (`IsGuessAlgorithm`), and Lemma 17 provides one
(`exists_isGuessAlgorithm`). The statement of the proposition does not assert it. -/
theorem walkAlong_eq_of_isGuessAlgorithm
    {R : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))} (hR : IsGuessAlgorithm R)
    (c : Equiv.Perm ℕ+) (m : ℕ+ → ℕ+) (h : List Bool) :
    (∀ z, answer R c (walkInput c m h) = some (some [z]) →
      walkAlong c m h = .guess (((z : ℤ) + displacement (chainMove c m) h.length).toNat.toPNat')) ∧
    ((¬ ∃ z, answer R c (walkInput c m h) = some (some [z])) →
      walkAlong c m h = .move (chainMove c m (h.length + 1))) := by
  obtain ⟨v, hv, -, -, hsing⟩ := hR c (walkInput c m h)
  rw [consistentStartsOfHistory_walkInput] at hsing
  refine ⟨fun z hz => ?_, fun hno => ?_⟩
  · -- `S_t = {z}`: the walk guesses `z + D_t`
    rw [hv, Option.some.injEq] at hz
    have hS : ∃ z', consistentStartsOfHistory c (displacement (chainMove c m)) h = {z'} :=
      ⟨z, (hsing z).mpr hz⟩
    have hchoose : Classical.choose hS = z :=
      Set.singleton_eq_singleton_iff.mp ((Classical.choose_spec hS).symm.trans ((hsing z).mpr hz))
    dsimp only [walkAlong]
    rw [dite_eq_left hS, hchoose]
  · -- `S_t` is no singleton: the walk moves
    have hS : ¬ ∃ z', consistentStartsOfHistory c (displacement (chainMove c m)) h = {z'} :=
      fun ⟨z, hz⟩ => hno ⟨z, by rw [hv, (hsing z).mp hz]⟩
    dsimp only [walkAlong]
    rw [dite_eq_right hS]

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

Proof, as in the paper. Every permutation without an identity tail has a right number
(`exists_isRightNumber`): it has infinitely many jump records, all of positive height (Lemma 6); if
their heights are unbounded, `k = 0` is right, and otherwise they take finitely many values, one of
which occurs infinitely often. Given `k` and a start `y`, the algorithm (`oneNumberRule`) puts
`m_0 := 0` and chooses `m_1, m_2, …` in turn: to choose `m_y` it goes through the cells
`m ≥ m_{y-1} + 2`, reading the labels of the cells `1, …, m`, which give `M_{m-1}`, whether `m` is a
jump record, and its height (`rightCheckAt`, `nextRightRecordAt`). It takes the first jump record of
height `k` if `k ≥ 1`, and the first of height at least `a_{y-1}`, with `a_0 := 1`, if `k = 0`; when
`k` is right, one exists (`exists_isJumpRecord_height_eq`, `exists_isJumpRecord_height_ge`). So the
algorithm answers, with the records that the proof chooses (`answer_oneNumberRule`), and it is
computable (`primrec_oneNumberRule`). Either way the records form a record chain
(`rightChain_isRecordChain`): for `k ≥ 1` their debts `2⌊(k + y)/2⌋` never decrease, and for
`k = 0` their heights never decrease, which, as in the proof of Lemma 9(i), gives debts that never
decrease. The walk along it wins by Theorem 10, its moves fixed in advance
(`walks_along_record_chains_win`, `isFixedWalk_iff`). Its moves are computed from the records and
their heights (`answer_oneNumberMovesRule`, `computable_oneNumberMovesRule`), and Lemma 17 computes
its guess (`walkAlong_eq_of_isGuessAlgorithm`, with an algorithm that Lemma 17 provides,
`exists_isGuessAlgorithm`); the statement does not assert these two facts.
-/
theorem one_number_is_enough :
    (∀ c : Equiv.Perm ℕ+, ¬ HasIdentityTail c → ∃ k, IsRightNumber c k) ∧
    ∃ R : ℕ × ℕ+ → List ℕ+ → Option ℕ+, Computable₂ R ∧
      ∀ c : Equiv.Perm ℕ+, ¬ HasIdentityTail c → ∀ k, IsRightNumber c k →
        ∃ m, IsRecordChain c m ∧ (∀ y, answer R c (k, y) = some (m y)) ∧
          IsFixedWalk (walkAlong c m) ∧ ∀ x : ℕ+, WinsOn c (walkAlong c m) x := by
  refine ⟨exists_isRightNumber, oneNumberRule, primrec_oneNumberRule.to_comp, fun c hc k hk => ?_⟩
  -- the chosen records form a record chain, which the algorithm chooses
  have hm := rightChain_isRecordChain hk
  -- the walk along it wins by Theorem 10, and its moves are fixed in advance
  obtain ⟨hwin, -, hfixed⟩ := walks_along_record_chains_win c hc
  exact ⟨rightChain c k, hm, answer_oneNumberRule hk, (isFixedWalk_iff _).mpr (hfixed _ hm),
    hwin _ hm⟩

end TrolleyRetrieval
