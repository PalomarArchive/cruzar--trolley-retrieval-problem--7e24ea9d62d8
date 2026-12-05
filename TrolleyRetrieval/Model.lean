/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib
public import TrolleyRetrieval.Definitions

/-!
# Section 2 of the paper: the setup and the game model

Supporting lemmas about the formal setup of Section 2 (`report`, `displacement`), the game model
of Definition 2 (`step`, `play`, `WinsOn`) and the consistent-start set of Definition 3
(`consistentStarts`), which the proofs of the later sections use. The definitions themselves are
the byte-identical copies of the Challenge's, in `TrolleyRetrieval.Definitions`.

* Reports and displacements: a report at a cell is the indicator `1[c(n) < t]` (`report_coe`),
  `D_0 = 0` and `D_{t+1} = D_t + d_{t+1}`, and what Section 2 notes: the bound `|D_t| ≤ t`
  (`abs_displacement_le`) and the parity `D_t ≡ t (mod 2)` (`displacement_parity`). The proof of
  Theorem 1 uses the parity in its case (i) and the bound in its case (ii).
* The play: one stage at a time (`play_succ`); a stopped play stays stopped; a running play at stage
  `m` has a history of `m` reports and keeps the trolley on the track; the moves it makes form a
  sequence `d_1, d_2, …` (`playMove`) whose displacement is the play's; and a strategy wins on `z`
  exactly when its play against `z` reaches a correct guess (`winsOn_iff`).
* Lockstep (`play_eq_of_mem_consistentStarts`): a start that stays on the track and reproduces every
  report of a play is played identically, since the strategy sees the same history. This is the
  step "Being deterministic, against identical report streams it makes the identical sequence of
  moves" of the proof of Theorem 1.
-/

@[expose] public section

namespace TrolleyRetrieval

/-! ## Reports and displacements (Section 2) -/

/-- At a cell `n ≥ 1`, `report` is the indicator `1[c(n) < t]` of Section 2. -/
theorem report_coe (c : Equiv.Perm ℕ+) (n : ℕ+) (t : ℕ) :
    report c n t = decide ((c n : ℕ) < t) := by
  unfold report
  rw [decide_eq_decide]
  constructor
  · rintro ⟨m, hm, hlt⟩
    have hmn : m = n := PNat.coe_inj.mp (by exact_mod_cast hm)
    exact hmn ▸ hlt
  · exact fun h => ⟨n, rfl, h⟩

/-- A position `k ≥ 1` is a cell. -/
theorem exists_pnat_of_one_le {k : ℤ} (hk : 1 ≤ k) : ∃ n : ℕ+, (n : ℤ) = k :=
  ⟨⟨k.toNat, by omega⟩, by simp; omega⟩

/-- A move is `1` or `-1`. -/
theorem units_coe_eq_one_or (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- `D_0 = 0`: the displacement at time `0` is the empty sum. -/
theorem displacement_zero (d : ℕ → ℤˣ) : displacement d 0 = 0 := by
  simp [displacement]

/-- `D_{t+1} = D_t + d_{t+1}`: each time adds one move. -/
theorem displacement_succ (d : ℕ → ℤˣ) (t : ℕ) :
    displacement d (t + 1) = displacement d t + d (t + 1) := by
  rw [displacement, displacement, Finset.sum_Icc_succ_top (by omega)]

/-- `|D_t| ≤ t`, which Section 2 notes: each of the first `t` moves changes the displacement by
`±1`. Case (ii) of the proof of Theorem 1 uses this bound (`t ≥ |j|` with `j = D_t`), and so does
the non-negativity of the debt, in Section 4 (`debt_nonneg_even_monotone`). -/
theorem abs_displacement_le (d : ℕ → ℤˣ) (t : ℕ) : |displacement d t| ≤ t := by
  induction t with
  | zero => simp [displacement_zero]
  | succ t ih =>
    rw [displacement_succ, abs_le]
    rw [abs_le] at ih
    rcases units_coe_eq_one_or (d (t + 1)) with h | h <;> rw [h] <;> push_cast <;> omega

/-- The parity of the displacement, which Section 2 notes: for every sequence of moves
`d_1, d_2, … ∈ {-1, +1}` (units of `ℤ`) and every time `t`, the displacement
`D_t = d_1 + ⋯ + d_t` is congruent to `t` modulo `2`, as integers, since each move changes it by
`±1`. Case (i) of the proof of Theorem 1 uses it (`j ≡ t (mod 2)` with `j = D_t`), and so does the
parity of the debt (`debt_nonneg_even_monotone`). -/
theorem displacement_parity (d : ℕ → ℤˣ) (t : ℕ) : displacement d t ≡ t [ZMOD 2] := by
  induction t with
  | zero => simp [displacement_zero, Int.ModEq]
  | succ t ih =>
    rw [displacement_succ]
    unfold Int.ModEq at ih ⊢
    rcases units_coe_eq_one_or (d (t + 1)) with h | h <;> rw [h] <;> push_cast <;> omega

/-! ## The play (Definition 2) -/

section Play

variable {c : Equiv.Perm ℕ+} {σ : Strategy} {z : ℕ+}

/-- At stage `0` the play is running, with the displacement `D_0 = 0` and the empty history. -/
theorem play_zero : play c σ z 0 = .running 0 [] :=
  rfl

/-- The play advances one stage at a time: stage `m + 1` is `step` applied to stage `m`. -/
theorem play_succ (m : ℕ) : play c σ z (m + 1) = step c σ z (play c σ z m) :=
  Function.iterate_succ_apply' _ _ _

/-- A play that has stopped with a win stays stopped with a win. -/
theorem play_won_of_le {m n : ℕ} (h : play c σ z m = .won) (hmn : m ≤ n) :
    play c σ z n = .won := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [play_succ, ih]; rfl

/-- A play that has stopped with a loss stays stopped with a loss. -/
theorem play_lost_of_le {m n : ℕ} (h : play c σ z m = .lost) (hmn : m ≤ n) :
    play c σ z n = .lost := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [play_succ, ih]; rfl

/-- A play running at stage `n` was running at every earlier stage. -/
theorem play_running_of_le {m n : ℕ} {D : ℤ} {h : List Bool}
    (hn : play c σ z n = .running D h) (hmn : m ≤ n) :
    ∃ D' h', play c σ z m = .running D' h' := by
  cases hm : play c σ z m with
  | running D' h' => exact ⟨D', h', rfl⟩
  | won => rw [play_won_of_le hm hmn] at hn; cases hn
  | lost => rw [play_lost_of_le hm hmn] at hn; cases hn

/-- A play running at stage `m + 1` was running at stage `m`, where `σ` made a move `d` that did
not reach the cliff; the history grew by the report at the new position. -/
theorem play_succ_eq_running {m : ℕ} {D' : ℤ} {h' : List Bool}
    (hplay : play c σ z (m + 1) = .running D' h') :
    ∃ D h d, play c σ z m = .running D h ∧ σ h = .move d ∧ (z : ℤ) + (D + d) ≠ 0 ∧
      D' = D + d ∧ h' = h ++ [report c (z + (D + d)) (h.length + 1)] := by
  rw [play_succ] at hplay
  cases hm : play c σ z m with
  | running D h =>
    rw [hm] at hplay
    cases hσ : σ h with
    | guess g =>
      simp only [step, hσ] at hplay
      split_ifs at hplay
    | move d =>
      simp only [step, hσ] at hplay
      split_ifs at hplay with hcliff
      cases hplay
      exact ⟨D, h, d, rfl, hσ, hcliff, rfl, rfl⟩
  | won => rw [hm] at hplay; cases hplay
  | lost => rw [hm] at hplay; cases hplay

/-- The stage of a running play is the length of its history. -/
theorem play_running_length {m : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c σ z m = .running D h) : h.length = m := by
  induction m generalizing D h with
  | zero => cases hplay; rfl
  | succ m ih =>
    obtain ⟨D₀, h₀, d, hm, -, -, -, rfl⟩ := play_succ_eq_running hplay
    simp [ih hm]

/-- A running play keeps the trolley on the track: its current cell `z + D` is `≥ 1`. -/
theorem play_running_pos {m : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c σ z m = .running D h) : 1 ≤ (z : ℤ) + D := by
  induction m generalizing D h with
  | zero =>
    cases hplay
    have := z.pos
    omega
  | succ m ih =>
    obtain ⟨D₀, h₀, d, hm, -, hcliff, rfl, -⟩ := play_succ_eq_running hplay
    have := ih hm
    rcases units_coe_eq_one_or d with hd | hd <;> rw [hd] at hcliff ⊢ <;> omega

/-- The move `d_t` made by the play of `σ` against `z` at time `t ≥ 1`, that is, at stage `t - 1`:
the move of `σ` on the history of stage `t - 1`, if the play is running there and `σ` moves.
Otherwise (the play has stopped, or `σ` guesses there) the value `1` is a placeholder, on which no
compared statement relies; `displacement` never reads the value at index `0`, `playMove c σ z 0`. -/
noncomputable def playMove (c : Equiv.Perm ℕ+) (σ : Strategy) (z : ℕ+) (t : ℕ) : ℤˣ :=
  match play c σ z (t - 1) with
  | .running _ h =>
    match σ h with
    | .move d => d
    | .guess _ => 1
  | _ => 1

/-- The displacement of a running play is the displacement `D_m = d_1 + ⋯ + d_m` of the moves it
made. -/
theorem displacement_playMove {m : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c σ z m = .running D h) : displacement (playMove c σ z) m = D := by
  induction m generalizing D h with
  | zero => cases hplay; exact displacement_zero _
  | succ m ih =>
    obtain ⟨D₀, h₀, d, hm, hσ, -, rfl, -⟩ := play_succ_eq_running hplay
    rw [displacement_succ, ih hm]
    simp [playMove, hm, hσ]

/-- Up to any stage at which it is running, the play keeps the trolley on the track: `z + D_t ≥ 1`
for the displacement `D_t` of its moves, at every time `t ≤ m`. -/
theorem one_le_add_displacement_playMove {m : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c σ z m = .running D h) {t : ℕ} (htm : t ≤ m) :
    1 ≤ (z : ℤ) + displacement (playMove c σ z) t := by
  obtain ⟨D', h', ht⟩ := play_running_of_le hplay htm
  rw [displacement_playMove ht]
  exact play_running_pos ht

/-- **Lockstep.** Let the play of `σ` against `z` be running at stage `m`, and let `z'` be a start
that stayed on the track and reproduced every report of that play through time `m` (it lies in the
consistent-start set `S_m` of Definition 3, for the play's displacements `D_s` and its reports
`ρ_s = 1[c(z + D_s) < s]`). Then the play of `σ` against `z'` is in the same state at stage `m`:
`σ` sees the same history at every stage, so it makes the same moves. -/
theorem play_eq_of_mem_consistentStarts {m : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c σ z m = .running D h) {z' : ℕ+}
    (hz' : z' ∈ consistentStarts c (displacement (playMove c σ z))
      (fun s => report c (z + displacement (playMove c σ z) s) s) m) :
    play c σ z' m = .running D h := by
  induction m generalizing D h with
  | zero => cases hplay; rfl
  | succ m ih =>
    obtain ⟨D₀, h₀, d, hm, hσ, -, rfl, rfl⟩ := play_succ_eq_running hplay
    have hz'm : z' ∈ consistentStarts c (displacement (playMove c σ z))
        (fun s => report c (z + displacement (playMove c σ z) s) s) m :=
      fun s hs hsm => hz' s hs (by omega)
    obtain ⟨hpos, hrep⟩ := hz' (m + 1) (by omega) le_rfl
    have hD : displacement (playMove c σ z) (m + 1) = D₀ + d := displacement_playMove hplay
    simp only [hD] at hpos hrep
    have hne : ¬ ((z' : ℤ) + (D₀ + d) = 0) := by omega
    have hlen : h₀.length = m := play_running_length hm
    rw [play_succ, ih hm hz'm]
    simp only [step, hσ, hlen, hne, ↓reduceIte, hrep]

/-- A play that has stopped with a loss never wins. -/
theorem not_winsOn_of_play_lost {m : ℕ} (hlost : play c σ z m = .lost) : ¬ WinsOn c σ z := by
  rintro ⟨n, hn⟩
  rcases le_total m n with hmn | hnm
  · rw [play_lost_of_le hlost hmn] at hn; cases hn
  · rw [play_won_of_le hn hnm] at hlost; cases hlost

/-- `σ` wins on `z` exactly when its play against `z` reaches, at some stage `m`, a history on which
`σ` guesses the current cell `z + D_m`. -/
theorem winsOn_iff : WinsOn c σ z ↔
    ∃ m D h g, play c σ z m = .running D h ∧ σ h = .guess g ∧ (g : ℤ) = z + D := by
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => cases hn
    | succ n ih =>
      rw [play_succ] at hn
      cases hm : play c σ z n with
      | running D h =>
        rw [hm] at hn
        cases hσ : σ h with
        | guess g =>
          simp only [step, hσ] at hn
          split_ifs at hn with hg
          exact ⟨n, D, h, g, hm, hσ, hg⟩
        | move d =>
          simp only [step, hσ] at hn
          split_ifs at hn
      | won => exact ih hm
      | lost => rw [hm] at hn; cases hn
  · rintro ⟨m, D, h, g, hm, hσ, hg⟩
    refine ⟨m + 1, ?_⟩
    rw [play_succ, hm]
    simp [step, hσ, hg]

end Play

end TrolleyRetrieval
