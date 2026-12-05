/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib
public import TrolleyRetrieval.Framework

/-!
# Section 5 of the paper: jump records

Lemma 6 (`jump_records`) and Lemma 7 (`reading_a_jump_record`), compared, proved as in the paper,
with the Challenge's statements. The height `A(m) = c(m) - m` (`height`), the running maximum `M_n`
(`runningMax`) and jump records (`IsJumpRecord`, equation (1)) are the Challenge's definitions,
copied in `TrolleyRetrieval.Definitions`.

* The running maximum: a label `c(k)` of a cell `k ≤ n` is at most `M_n` (`label_le_runningMax`);
  `M_{n+1} = max(M_n, c(n + 1))` (`runningMax_succ`); `M_n ≥ n` (`le_runningMax`), which Section 5
  states before Lemma 6; and `M_n` is itself a label (`exists_label_eq_runningMax`).
* Lemma 6, in the three steps of the paper's proof: a jump record has positive height
  (`height_pos_of_isJumpRecord`); if no cell from `N₀` on is a jump record, then, the labels being
  distinct (`label_ne_runningMax`, through `exists_label_eq_runningMax`), `M_n - n` is eventually a
  constant `B`, and `c(n) = n + B` beyond some cell `N`
  (`exists_label_eq_add_of_not_isJumpRecord`); and `B = 0`, because `c` is a bijection
  (`eq_zero_of_label_eq_add`). So finitely many jump records would give an identity tail.
* Lemma 7: the start `y` stands on the record `m` and reports "No"; every smaller start stands on an
  earlier cell, whose label is at most `M_{m-1} ≤ c(m) - 2` (`label_le_runningMax`), and reports
  "Yes".
-/

@[expose] public section

namespace TrolleyRetrieval

/-! ## The running maximum -/

/-- A label `c(k)` of a cell `k ≤ n` is at most the running maximum `M_n`. -/
theorem label_le_runningMax (c : Equiv.Perm ℕ+) (k : ℕ+) {n : ℕ} (hkn : (k : ℕ) ≤ n) :
    (c k : ℕ) ≤ runningMax c n := by
  have hk : (k : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨k.pos, hkn⟩
  have h := Finset.le_sup (f := fun j : ℕ => (c j.toPNat' : ℕ)) hk
  simp only [PNat.coe_toPNat'] at h
  exact h

/-- One more cell: `M_{n+1} = max(M_n, c(n + 1))`. So the running maximum never decreases, and it
climbs exactly at the cells whose label beats every earlier one. -/
theorem runningMax_succ (c : Equiv.Perm ℕ+) (n : ℕ) :
    runningMax c (n + 1) = max (runningMax c n) (c n.succPNat : ℕ) := by
  unfold runningMax
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (a := 1) (b := n) (by omega), Finset.sup_insert,
    sup_comm]
  rfl

/-- `M_n ≥ n`, which Section 5 states before Lemma 6: the labels `c(1), …, c(n)` are `n` distinct
positive integers, all at most `M_n`. The first step of the proof of Lemma 6 uses it at `m - 1`, and
the second step uses that the integers `M_n - n` are non-negative. -/
theorem le_runningMax (c : Equiv.Perm ℕ+) (n : ℕ) : n ≤ runningMax c n := by
  -- the labels `c(1), …, c(n)` are distinct ...
  have hinj : Set.InjOn (fun k : ℕ => (c k.toPNat' : ℕ)) (Finset.Icc 1 n) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have h := congrArg PNat.val (c.injective (PNat.coe_injective hab))
    rwa [PNat.toPNat'_coe (n := a) (by omega), PNat.toPNat'_coe (n := b) (by omega)] at h
  -- ... positive integers, all at most `M_n`
  have hsub : (Finset.Icc 1 n).image (fun k : ℕ => (c k.toPNat' : ℕ)) ⊆
      Finset.Icc 1 (runningMax c n) := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Icc.mpr ⟨(c _).pos, Finset.le_sup (f := fun j : ℕ => (c j.toPNat' : ℕ)) hk⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.card_Icc] at hcard
  omega

/-- For `n ≥ 1` the running maximum `M_n` is itself a label: `M_n = c(k)` for some cell `k ≤ n`. The
step of the proof of Lemma 6 that rules out `c(n) = M_{n-1}` uses it (`label_ne_runningMax`). -/
theorem exists_label_eq_runningMax (c : Equiv.Perm ℕ+) {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ+, (k : ℕ) ≤ n ∧ (c k : ℕ) = runningMax c n := by
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 n)
    (Finset.nonempty_Icc.mpr hn) (fun k : ℕ => (c k.toPNat' : ℕ))
  have hj' := Finset.mem_Icc.mp hj
  refine ⟨j.toPNat', ?_, hmax.symm⟩
  rw [PNat.toPNat'_coe (by omega)]
  exact hj'.2

/-! ## Lemma 6 -/

/-- The first step of the proof of Lemma 6: a jump record `m` has positive height, since
`c(m) ≥ M_{m-1} + 2 ≥ (m - 1) + 2` (`le_runningMax`); for `m = 1` this reads `c(1) ≥ 2`, with
`M_0 = 0`. -/
theorem height_pos_of_isJumpRecord (c : Equiv.Perm ℕ+) (m : ℕ+) (hm : IsJumpRecord c m) :
    0 < height c m := by
  have hM := le_runningMax c ((m : ℕ) - 1)
  have hpos := m.pos
  unfold IsJumpRecord at hm
  unfold height
  omega

/-- The step of the proof of Lemma 6 "`c(n) ≠ M_{n-1}` because the labels are distinct", for a cell
`n ≥ 2`: `M_{n-1}` is the label of some cell `k ≤ n - 1` (`exists_label_eq_runningMax`), not of
`n`. -/
theorem label_ne_runningMax (c : Equiv.Perm ℕ+) {n : ℕ+} (hn : 2 ≤ (n : ℕ)) :
    (c n : ℕ) ≠ runningMax c ((n : ℕ) - 1) := by
  obtain ⟨k, hk, hlab⟩ := exists_label_eq_runningMax c (n := (n : ℕ) - 1) (by omega)
  intro h
  have hkn : k = n := c.injective (PNat.coe_injective (hlab.trans h.symm))
  rw [hkn] at hk
  omega

/-- The second step of the proof of Lemma 6. Suppose that no cell `n ≥ N₀` is a jump record, as
when there are only finitely many jump records, all smaller than the cell `N₀`; here `N₀ ≥ 2`, which
`jump_records` provides, so that `M_{n-1}` is a label. Every such cell has `c(n) ≤ M_{n-1} + 1`, and
`c(n) ≠ M_{n-1}` because the labels are distinct (`label_ne_runningMax`): either `c(n) < M_{n-1}`
and the running maximum stays put, or `c(n) = M_{n-1} + 1` and it climbs by one. Since `n` itself
grows by one from each cell to the next, the integers `M_n - n` change by `-1` in the first case and
by `0` in the second: they form a non-increasing sequence, from `N₀` on, of integers non-negative by
`le_runningMax`, so they are eventually a constant `B`: there is `N ≥ N₀` with `M_n = n + B` for all
`n ≥ N`. For a cell `n > N` the running maximum then climbs by exactly one, which happens only if
the new label is itself the new maximum: `c(n) = M_n = n + B`. -/
theorem exists_label_eq_add_of_not_isJumpRecord (c : Equiv.Perm ℕ+) (N₀ : ℕ) (hN₀ : 2 ≤ N₀)
    (h : ∀ n : ℕ+, N₀ ≤ (n : ℕ) → ¬ IsJumpRecord c n) :
    ∃ N B : ℕ, N₀ ≤ N ∧ (∀ n, N ≤ n → runningMax c n = n + B) ∧
      ∀ n : ℕ+, N < (n : ℕ) → (c n : ℕ) = n + B := by
  classical
  -- every cell `n ≥ N₀` has `c(n) ≤ M_{n-1} + 1`, and `c(n) ≠ M_{n-1}` because the labels are
  -- distinct: either `c(n) < M_{n-1}` and the running maximum stays put, or
  -- `c(n) = M_{n-1} + 1` and it climbs by one
  have hcases : ∀ n, N₀ ≤ n + 1 →
      runningMax c (n + 1) = runningMax c n ∨ runningMax c (n + 1) = runningMax c n + 1 := by
    intro n hn
    have hn' := h n.succPNat (by rw [Nat.succPNat_coe]; exact hn)
    have hne := label_ne_runningMax c (n := n.succPNat) (by rw [Nat.succPNat_coe]; omega)
    unfold IsJumpRecord at hn'
    rw [Nat.succPNat_coe, Nat.succ_sub_one] at hn' hne
    rw [runningMax_succ]
    omega
  -- `n` grows by one, so `M_n - n` changes by `-1` in the first case and by `0` in the second:
  -- a non-increasing sequence of non-negative integers
  set g : ℕ → ℕ := fun k => runningMax c (N₀ + k) - (N₀ + k) with hg
  have hanti : Antitone g := antitone_nat_of_succ_le fun k => by
    have h2 := le_runningMax c (N₀ + k)
    simp only [hg, ← add_assoc]
    rcases hcases (N₀ + k) (by omega) with h1 | h1 <;> omega
  -- they are eventually constant, equal to their least value `B`
  have hex : ∃ b, ∃ k, g k = b := ⟨g 0, 0, rfl⟩
  obtain ⟨k₀, hk₀⟩ := Nat.find_spec hex
  have hconst : ∀ k, k₀ ≤ k → g k = Nat.find hex := fun k hk =>
    le_antisymm (hk₀ ▸ hanti hk) (Nat.find_min' hex ⟨k, rfl⟩)
  -- so `M_n = n + B` for all `n ≥ N := N₀ + k₀`
  have hM : ∀ n, N₀ + k₀ ≤ n → runningMax c n = n + Nat.find hex := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = N₀ + k := ⟨n - N₀, by omega⟩
    have h1 := hconst k (by omega)
    have h2 := le_runningMax c (N₀ + k)
    simp only [hg] at h1
    omega
  refine ⟨N₀ + k₀, Nat.find hex, by omega, hM, fun n hn => ?_⟩
  -- beyond `N` the running maximum climbs by exactly one, so the new label is the new maximum
  have hpred := PNat.natPred_add_one n
  have h1 := hM n (by omega)
  have h0 := hM n.natPred (by omega)
  have hsucc := runningMax_succ c n.natPred
  rw [hpred, PNat.succPNat_natPred] at hsucc
  rcases max_choice (runningMax c n.natPred) (c n : ℕ) with hmax | hmax <;> rw [hmax] at hsucc <;>
    omega

/-- The third step of the proof of Lemma 6: if `c(n) = n + B` for every cell `n > N`, then `B = 0`.
The cells `n > N` carry labels `n + B ≥ N + B + 1`; since `c` is a bijection, the labels
`1, …, N + B` are carried by the cells `1, …, N`, one label per cell, which forces `N + B ≤ N`. -/
theorem eq_zero_of_label_eq_add (c : Equiv.Perm ℕ+) (N B : ℕ)
    (h : ∀ n : ℕ+, N < (n : ℕ) → (c n : ℕ) = n + B) : B = 0 := by
  -- a label `ℓ ≤ N + B` is carried by the cell `c⁻¹(ℓ)`, which is not `> N`
  have hmaps : Set.MapsTo (fun ℓ : ℕ => (c.symm ℓ.toPNat' : ℕ)) (Finset.Icc 1 (N + B))
      (Finset.Icc 1 N) := by
    intro ℓ hℓ
    simp only [Finset.coe_Icc, Set.mem_Icc] at hℓ ⊢
    refine ⟨(c.symm _).pos, not_lt.mp fun hgt => ?_⟩
    have h1 := h _ hgt
    rw [Equiv.apply_symm_apply, PNat.toPNat'_coe (n := ℓ) (by omega)] at h1
    omega
  -- one label per cell
  have hinj : Set.InjOn (fun ℓ : ℕ => (c.symm ℓ.toPNat' : ℕ)) (Finset.Icc 1 (N + B)) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have h1 := congrArg PNat.val (c.symm.injective (PNat.coe_injective hab))
    rwa [PNat.toPNat'_coe (n := a) (by omega), PNat.toPNat'_coe (n := b) (by omega)] at h1
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Icc, Nat.card_Icc] at hcard
  omega

/-- **Lemma 6 (Jump records)**

> Every jump record has positive height. If $c$ has no identity tail, there are infinitely many
> jump records.

Formal reading: every jump record `m` has `height c m > 0`; if `c` has no identity tail, the set of
jump records (a set of cells) is infinite.

Proof, as in the paper, in three steps. A jump record has positive height, since `M_{m-1} ≥ m - 1`
(`height_pos_of_isJumpRecord`, through `le_runningMax`). Suppose that there are only finitely many
jump records, all smaller than some cell `N₀`. Every cell `n ≥ N₀` has `c(n) ≤ M_{n-1} + 1`, and
`c(n) ≠ M_{n-1}` because the labels are distinct (`label_ne_runningMax`), so `M_n - n` is eventually
a constant `B`, and `c(n) = n + B` beyond some cell `N`
(`exists_label_eq_add_of_not_isJumpRecord`); `B = 0`, because `c` is a bijection
(`eq_zero_of_label_eq_add`); so `c(n) = n` for all `n > N`, an identity tail, contrary to the
hypothesis.
-/
theorem jump_records (c : Equiv.Perm ℕ+) :
    (∀ m : ℕ+, IsJumpRecord c m → 0 < height c m) ∧
      (¬ HasIdentityTail c → {m : ℕ+ | IsJumpRecord c m}.Infinite) := by
  refine ⟨height_pos_of_isJumpRecord c, fun hc => ?_⟩
  by_contra hfin
  apply hc
  -- only finitely many jump records, all smaller than some cell `N₀ = b + 1 ≥ 2`
  obtain ⟨b, hb⟩ := (Set.not_infinite.mp hfin).bddAbove
  have hnot : ∀ n : ℕ+, (b : ℕ) + 1 ≤ (n : ℕ) → ¬ IsJumpRecord c n := fun n hn hj => by
    have := (PNat.coe_le_coe _ _).mpr (hb hj)
    omega
  -- `c(n) = n + B` beyond some cell `N`, and `B = 0`
  obtain ⟨N, B, -, -, hlab⟩ := exists_label_eq_add_of_not_isJumpRecord c ((b : ℕ) + 1)
    (by have := b.pos; omega) hnot
  have hB := eq_zero_of_label_eq_add c N B hlab
  -- so `c(n) = n` for all `n > N`: an identity tail
  refine ⟨N.succPNat, fun n hn => PNat.coe_injective ?_⟩
  have hn' := (PNat.coe_le_coe _ _).mpr hn
  rw [Nat.succPNat_coe] at hn'
  rw [hlab n (by omega), hB, add_zero]

/-! ## Lemma 7 -/

/-- **Lemma 7 (Reading a jump record)**

> Let $m$ be a jump record and $y$ an integer with $1\le y<m$. If at some time $T$ with $c(m)-1\le
> T\le c(m)$ the play has displacement $D_T=m-y$, then at time $T$ the start $y$ reports "No",
> while every start $x$ with $1\le x<y$ reports "Yes".

Formal reading: stated for any displacement sequence `D`, of which a play's is a special case; only
its value `D T` matters. A start `z` reports "Yes" at time `T` when `report c (z + D T) T = true`
(Section 4). Starts are positive (`y x : ℕ+`), so `1 ≤ y` and `1 ≤ x` are built in; `c(m) - 1 ≤ T`
is subtraction in `ℕ`, exact since `c(m) ≥ 1`.

Proof, as in the paper: at time `T` the start `y` stands on the cell `y + D_T = m`, whose label
`c(m)` is at least `T`, so it reports "No". A start `x < y` stands on the cell
`x + D_T = m - (y - x)`, which lies strictly to the left of `m` and, as `y < m`, on the track; its
label is one of `c(1), …, c(m - 1)` (`label_le_runningMax`), so by equation (1) it is at most
`M_{m-1} ≤ c(m) - 2 < T`, and it reports "Yes".
-/
theorem reading_a_jump_record (c : Equiv.Perm ℕ+) (m : ℕ+) (hm : IsJumpRecord c m) (y : ℕ+)
    (hy : y < m) (T : ℕ) (hT : (c m : ℕ) - 1 ≤ T ∧ T ≤ (c m : ℕ)) (D : ℕ → ℤ)
    (hD : D T = (m : ℤ) - y) :
    report c (y + D T) T = false ∧ ∀ x : ℕ+, x < y → report c (x + D T) T = true := by
  unfold IsJumpRecord at hm
  have hym := (PNat.coe_lt_coe _ _).mpr hy
  refine ⟨?_, fun x hx => ?_⟩
  · -- the start `y` stands on the cell `y + D_T = m`, whose label `c(m)` is at least `T`: No
    have hcell : (y : ℤ) + D T = (m : ℤ) := by
      rw [hD]
      ring
    rw [hcell, report_coe]
    exact decide_eq_false (by omega)
  · -- a start `x < y` stands on the cell `x + D_T = m - (y - x)`, to the left of `m` and, as
    -- `y < m`, on the track
    have hxy := (PNat.coe_lt_coe _ _).mpr hx
    have hxpos := x.pos
    obtain ⟨k, hk⟩ := exists_pnat_of_one_le (k := (x : ℤ) + D T) (by rw [hD]; omega)
    have hkm : (k : ℕ) ≤ (m : ℕ) - 1 := by omega
    -- its label is one of `c(1), …, c(m - 1)`, so at most `M_{m-1} ≤ c(m) - 2 < T`: Yes
    have hlab := label_le_runningMax c k hkm
    rw [← hk, report_coe]
    exact decide_eq_true (by omega)

end TrolleyRetrieval
