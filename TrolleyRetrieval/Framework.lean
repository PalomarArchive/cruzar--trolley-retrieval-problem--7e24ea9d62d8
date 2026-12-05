/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib
public import TrolleyRetrieval.Model

/-!
# Section 4 of the paper: the framework of the winning direction

Proposition 5 (`clock_finiteness`, compared) and, as supporting lemmas, the facts of Section 4 that
the proofs of Proposition 5, Theorem 10 and Theorem 13 use, in the paper's order. The
consistent-start set `S_t` is Definition 3, the Challenge's `consistentStarts` (copied in
`TrolleyRetrieval.Definitions`). For the play of a strategy `σ` against a start `x`, `S_t` is
`consistentStarts` applied to the play's displacements and the reports of the true start:
```
consistentStarts c (displacement (playMove c σ x))
  (fun s => report c (x + displacement (playMove c σ x) s) s) t
```
Under displacements `D`, a start `z` reports "Yes" at time `s` when `report c (z + D s) s = true`:
at a cell `z + D_s ≥ 1` this is the indicator `1[c(z + D_s) < s]` (`report_coe`), and a start off
the track reports "No" (the convention of `report`, Section 2).

* The facts about `S_t` that Section 4 states: monotonicity (`consistentStarts_antitone`),
  non-emptiness (`self_mem_consistentStarts`), and `S_t` is a function of the observed history
  (`consistentStarts_eq_consistentStartsOfHistory`, through the moves `historyMove` of `σ` along a
  history). The proof of the third uses the history of a running play: an earlier stage's history
  is a prefix (`play_running_take`), the history records the reports (`play_running_getD`), and
  `historyMove` makes the play's moves (`playMove_eq_historyMove`); and `S_t` and `D_t` read the
  times `1, …, t` only (`consistentStarts_congr`, `displacement_congr`).
* The win condition (`consistentStarts_singleton_retrieves`), which the proof of Theorem 10 uses,
  and its converse (`consistentStarts_eq_singleton_of_guess`), used by the proof of Theorem 13(a).
* Proposition 5 (`clock_finiteness`, compared), proved as in the paper: exactly `t - 1` cells carry
  a label below `t` (`encard_labels_lt`); the starts that report "Yes" at time `t` stand on distinct
  such cells (`encard_reportsYes_le`); and later sets are subsets, by monotonicity.
* The debt `δ_t = t - D_t` (`debt`): it is non-negative, even, twice the number of left steps, and
  never decreases (`debt_nonneg_even_monotone`). Section 7 uses it, in the appointment rule and in
  the proof of Theorem 13.
-/

@[expose] public section

namespace TrolleyRetrieval

/-! ## The consistent-start set and the win condition -/

/-- Monotonicity of the consistent-start set, which Section 4 states (`S_1 ⊇ S_2 ⊇ ⋯`, since each
step only adds constraints): for any displacements `D` and reports `ρ`, of which a realized play's
are a special case, `t ↦ S_t` is antitone, `S_{t'} ⊆ S_t` whenever `t ≤ t'`; the chain starts at
`S_0`, the set of all starts. The last step of the proof of Proposition 5 ("later sets are subsets
of `S_t` by monotonicity") uses it, and so does the proof of Theorem 10 ("no start ever re-enters
`S`"). -/
theorem consistentStarts_antitone (c : Equiv.Perm ℕ+) (D : ℕ → ℤ) (ρ : ℕ → Bool) :
    Antitone (consistentStarts c D ρ) := by
  -- a start of `S_{t'}` satisfies the constraints at every time `s ≤ t'`, so at every `s ≤ t`
  intro t t' htt' z hz s hs hst
  exact hz s hs (hst.trans htt')

/-- Non-emptiness of the consistent-start set, which Section 4 states: the true start `x` lies in
`S_t` at every time Bob is still alive, since it reproduces its own reports and has stayed safe, so
`|S_t| ≥ 1` (`Set.encard`). Bob is still alive at time `t` when the play of `σ` against `x` is
running at stage `t` (no guess yet, and the trolley has not reached the cliff). The play's
consistent-start set `S_t` is that of Definition 3 for its displacements
`D_s = displacement (playMove c σ x) s` and its reports `ρ_s = 1[c(x + D_s) < s]`. The win
condition (`consistentStarts_singleton_retrieves`) and the proof of Theorem 10 ("`x^* ∈ S_t` at
every time") use it. -/
theorem self_mem_consistentStarts (c : Equiv.Perm ℕ+) (σ : Strategy) (x : ℕ+) (t : ℕ) {D : ℤ}
    {h : List Bool} (hplay : play c σ x t = .running D h) :
    let S := consistentStarts c (displacement (playMove c σ x))
      (fun s => report c (x + displacement (playMove c σ x) s) s) t
    x ∈ S ∧ 1 ≤ S.encard := by
  dsimp only
  -- the true start reproduces its own reports and, the play running, has stayed safe
  have hx : x ∈ consistentStarts c (displacement (playMove c σ x))
      (fun s => report c (x + displacement (playMove c σ x) s) s) t := by
    intro s _ hst
    exact ⟨one_le_add_displacement_playMove hplay hst, rfl⟩
  exact ⟨hx, Set.one_le_encard_iff_nonempty.mpr ⟨x, hx⟩⟩

/-- The move `d_t` that the strategy `σ` makes at time `t ≥ 1` along the history `h`: its action
on the prefix `(ρ_1, …, ρ_{t-1})` of `h` (`h.take (t - 1)`), when that action is a move. When `σ`
guesses on that prefix, the value `1` is a placeholder. If `h` is the history of a play running at
stage `t`, the action on the prefix of every time `1 ≤ s ≤ t` is a move, so no compared statement
relies on the placeholder; and `displacement` never reads the value at index `0`. These moves give
the displacements with which `S_t` is computed from the history alone
(`consistentStarts_eq_consistentStartsOfHistory`). -/
def historyMove (σ : Strategy) (h : List Bool) (t : ℕ) : ℤˣ :=
  match σ (h.take (t - 1)) with
  | .move d => d
  | .guess _ => 1

/-- Two sequences of moves that agree at the times `1, …, t` have the same displacement at time
`t`. -/
theorem displacement_congr {d d' : ℕ → ℤˣ} {t : ℕ} (h : ∀ s, 1 ≤ s → s ≤ t → d s = d' s) :
    displacement d t = displacement d' t :=
  Finset.sum_congr rfl fun s hs => by
    rw [Finset.mem_Icc] at hs
    rw [h s hs.1 hs.2]

/-- The consistent-start set at time `t` reads the displacements and the reports at the times
`1, …, t` only. -/
theorem consistentStarts_congr {c : Equiv.Perm ℕ+} {D D' : ℕ → ℤ} {ρ ρ' : ℕ → Bool} {t : ℕ}
    (h : ∀ s, 1 ≤ s → s ≤ t → D s = D' s ∧ ρ s = ρ' s) :
    consistentStarts c D ρ t = consistentStarts c D' ρ' t := by
  ext z
  constructor
  · intro hz s hs hst
    obtain ⟨hD, hρ⟩ := h s hs hst
    rw [← hD, ← hρ]
    exact hz s hs hst
  · intro hz s hs hst
    obtain ⟨hD, hρ⟩ := h s hs hst
    rw [hD, hρ]
    exact hz s hs hst

section History

variable {c : Equiv.Perm ℕ+} {σ : Strategy} {z : ℕ+}

/-- A play running at stage `t` with the history `h` was running at every stage `m ≤ t`, with the
history `h.take m`: the history grows by one report per stage. -/
theorem play_running_take {t : ℕ} {D : ℤ} {h : List Bool} (hplay : play c σ z t = .running D h)
    {m : ℕ} (hmt : m ≤ t) : ∃ D', play c σ z m = .running D' (h.take m) := by
  induction t generalizing D h with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact ⟨0, by rw [List.take_zero]; rfl⟩
  | succ t ih =>
    obtain ⟨D₀, h₀, d, hm, -, -, rfl, rfl⟩ := play_succ_eq_running hplay
    have hlen : h₀.length = t := play_running_length hm
    rcases Nat.lt_or_ge m (t + 1) with hlt | hge
    · obtain ⟨D', hD'⟩ := ih hm (by omega)
      exact ⟨D', by rw [List.take_append_of_le_length (by omega)]; exact hD'⟩
    · obtain rfl : m = t + 1 := by omega
      exact ⟨D₀ + d, by rw [List.take_of_length_le (by simp [hlen])]; exact hplay⟩

/-- The history of a running play records its reports: at stage `t`, for `1 ≤ s ≤ t`, its entry
`s - 1` is the report `1[c(z + D_s) < s]` of the start `z` at time `s`, with the play's
displacement `D_s`. -/
theorem play_running_getD {t : ℕ} {D : ℤ} {h : List Bool} (hplay : play c σ z t = .running D h)
    {s : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    h.getD (s - 1) false = report c (z + displacement (playMove c σ z) s) s := by
  induction t generalizing D h with
  | zero => exact absurd hst (by omega)
  | succ t ih =>
    obtain ⟨D₀, h₀, d, hm, -, -, rfl, rfl⟩ := play_succ_eq_running hplay
    have hlen : h₀.length = t := play_running_length hm
    rcases Nat.lt_or_ge s (t + 1) with hlt | hge
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact ih hm (by omega)
    · obtain rfl : s = t + 1 := by omega
      rw [List.getD_append_right _ _ _ _ (by omega), displacement_playMove hplay]
      simp [hlen]

/-- Along the history `h` of a play running at stage `t`, at every time `1 ≤ s ≤ t` the play's
move is the action of `σ` on the prefix `h.take (s - 1)`, the history of stage `s - 1`. At `s = 0`
both sides are the values at index `0`, which `displacement` never reads. -/
theorem playMove_eq_historyMove {t : ℕ} {D : ℤ} {h : List Bool}
    (hplay : play c σ z t = .running D h) {s : ℕ} (hst : s ≤ t) :
    playMove c σ z s = historyMove σ h s := by
  obtain ⟨D', hD'⟩ := play_running_take hplay (show s - 1 ≤ t by omega)
  cases hσ : σ (h.take (s - 1)) with
  | move d => simp [playMove, historyMove, hD', hσ]
  | guess g => simp [playMove, historyMove, hD', hσ]

end History

/-- `S_t` is Bob's information, a fact that Section 4 states: fix `σ`, and let its play against a
start `x` be running at stage `t`, with the history `h = (ρ_1, …, ρ_t)`. First, the realized
displacements `D_s`, `s ≤ t`, are those of the moves that `σ` makes on the prefixes of `h`
(`historyMove σ h`). Second, the play's consistent-start set `S_t` (as in
`self_mem_consistentStarts`) is `consistentStartsOfHistory c (displacement (historyMove σ h)) h`, a
set computed from `c`, `σ` and `h` alone; so `S_t`, and with it `|S_t|`, is a function of the
observed history, the same for every start whose play shows `h`. Nothing is claimed about
computability: a strategy is any function of the history (Definition 2). The walks along record
chains (Definition 8), the strategy `H` of Theorem 13 and the strategy of Theorem 20 compute `S_t`
with the Challenge's `consistentStartsOfHistory`; the proofs of Theorems 10 and 13(b) read that set
as the play's `S_t` through this lemma (`walkAlong_consistentStarts`,
`hoverThenMarch_consistentStarts`), and that of Theorem 20 through its own bridge
(`adaptOnce_consistentStarts`). -/
theorem consistentStarts_eq_consistentStartsOfHistory (c : Equiv.Perm ℕ+) (σ : Strategy)
    (x : ℕ+) (t : ℕ) {D : ℤ} {h : List Bool} (hplay : play c σ x t = .running D h) :
    (∀ s, s ≤ t → displacement (playMove c σ x) s = displacement (historyMove σ h) s) ∧
    consistentStarts c (displacement (playMove c σ x))
        (fun s => report c (x + displacement (playMove c σ x) s) s) t =
      consistentStartsOfHistory c (displacement (historyMove σ h)) h := by
  have hlen : h.length = t := play_running_length hplay
  -- the realized displacements are those of `σ` applied to the report prefixes
  have hdisp : ∀ s, s ≤ t → displacement (playMove c σ x) s = displacement (historyMove σ h) s :=
    fun s hst => displacement_congr fun k _ hks => playMove_eq_historyMove hplay (hks.trans hst)
  refine ⟨hdisp, ?_⟩
  -- and the reports are the entries of the history
  unfold consistentStartsOfHistory
  rw [hlen]
  exact consistentStarts_congr fun s hs hst =>
    ⟨hdisp s hst, (play_running_getD hplay hs hst).symm⟩

/-- The win condition of Section 4, which the proof of Theorem 10 uses: let the play of `σ` against
the true start `x` be running at stage `t`, with the history `h`, and let its consistent-start set
be a singleton, `S_t = {z}` (as in `self_mem_consistentStarts`). Then `z = x`, by non-emptiness;
the cell `z + D_t` is on the track (`1 ≤ z + D_t`), so it is a cell that Bob can guess; and a guess
of that cell at that stage (`σ h = guess g` with `g = z + D_t`) retrieves the trolley: the play
stops with a win, `play c σ x (t + 1) = won`, so `σ` wins on `x`. The guess is a hypothesis on
`σ`'s action at `h`; that Bob can make it, knowing only `h`, is
`consistentStarts_eq_consistentStartsOfHistory`. -/
theorem consistentStarts_singleton_retrieves (c : Equiv.Perm ℕ+) (σ : Strategy) (x : ℕ+)
    (t : ℕ) {D : ℤ} {h : List Bool} (hplay : play c σ x t = .running D h) (z : ℕ+)
    (hS : consistentStarts c (displacement (playMove c σ x))
      (fun s => report c (x + displacement (playMove c σ x) s) s) t = {z}) :
    z = x ∧ 1 ≤ (z : ℤ) + displacement (playMove c σ x) t ∧
      ∀ g : ℕ+, (g : ℤ) = z + displacement (playMove c σ x) t → σ h = .guess g →
        play c σ x (t + 1) = .won := by
  -- non-emptiness forces `z = x`
  obtain ⟨hx, -⟩ := self_mem_consistentStarts c σ x t hplay
  rw [hS, Set.mem_singleton_iff] at hx
  have hD : displacement (playMove c σ x) t = D := displacement_playMove hplay
  refine ⟨hx.symm, ?_, fun g hg hσ => ?_⟩
  · rw [← hx, hD]
    exact play_running_pos hplay
  · -- the guess names the trolley's current cell `x + D_t`
    have hg' : (g : ℤ) = x + D := by rw [hg, ← hx, hD]
    rw [play_succ, hplay]
    simp only [step, hσ, hg', ↓reduceIte]

/-- The converse of the win condition, which Section 4 states: a winning strategy guesses only when
the consistent-start set is a singleton. Let `σ` win on every start, and let its play against `x` be
running at the stage `t`, where `σ` guesses; `S_t` is the play's consistent-start set, as in
`self_mem_consistentStarts`. Two starts in `S_t` produce the same reports, hence the same guess
(lockstep, `play_eq_of_mem_consistentStarts`), but they stand on different cells, so the guess would
be wrong for one of them. Hence `S_t = {x}`. The proof of Theorem 13(a) uses it. -/
theorem consistentStarts_eq_singleton_of_guess {c : Equiv.Perm ℕ+} {σ : Strategy} {x : ℕ+}
    (hwin : ∀ z, WinsOn c σ z) {t : ℕ} {D : ℤ} {h : List Bool} {g : ℕ+}
    (hplay : play c σ x t = .running D h) (hg : σ h = .guess g) :
    consistentStarts c (displacement (playMove c σ x))
      (fun s => report c (x + displacement (playMove c σ x) s) s) t = {x} := by
  -- a guess at the stage `t` of a play that `σ` wins names the trolley's cell
  have hright : ∀ z : ℕ+, play c σ z t = .running D h → (g : ℤ) = z + D := by
    intro z hz
    by_contra hne
    refine not_winsOn_of_play_lost (m := t + 1) ?_ (hwin z)
    rw [play_succ, hz]
    simp only [step, hg, hne, ↓reduceIte]
  obtain ⟨hx, -⟩ := self_mem_consistentStarts c σ x t hplay
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun z hz => ?_⟩
  -- `z` is played in lockstep with `x`, so `σ` makes the same guess against both
  have h1 := hright z (play_eq_of_mem_consistentStarts hplay hz)
  have h2 := hright x hplay
  have h3 : ((z : ℕ) : ℤ) = ((x : ℕ) : ℤ) := by omega
  exact PNat.coe_injective (by exact_mod_cast h3)

/-! ## The clock: finiteness and debt -/

/-- The first step of the proof of Proposition 5: exactly `t - 1` cells `n` carry a label
`c(n) < t`, namely the preimages of the label values `1, …, t - 1` under the bijection `c` (none
when `t = 0`; `t - 1` is subtraction in `ℕ`). The count is `Set.encard`. -/
theorem encard_labels_lt (c : Equiv.Perm ℕ+) (t : ℕ) :
    {n : ℕ+ | (c n : ℕ) < t}.encard = (t - 1 : ℕ) := by
  -- the label values `1, …, t - 1`, as positive integers and as natural numbers
  have himg : ((↑) : ℕ+ → ℕ) '' {k : ℕ+ | (k : ℕ) < t} = ↑(Finset.Ico 1 t) := by
    ext n
    simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_Ico, Set.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k.pos, hk⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨n, h1⟩, h2, rfl⟩
  -- the cells with such a label are their preimages under the bijection `c`
  have hpre : {n : ℕ+ | (c n : ℕ) < t} = c ⁻¹' {k : ℕ+ | (k : ℕ) < t} :=
    rfl
  rw [hpre, Set.encard_preimage_of_bijective c.bijective, ← PNat.coe_injective.encard_image, himg,
    Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]

/-- The second step of the proof of Proposition 5: at most `t - 1` starts report "Yes" at time `t`
under the displacement `D_t`. A start `z` that reports "Yes" stands on a cell `z + D_t` with a label
below `t` (there are `t - 1` such cells, `encard_labels_lt`), and different starts stand on
different cells, since `D_t` is the same for all of them. The lemma counts the "Yes" reports at
every position, so it relies on the value of `report` off the track, "No" (Section 2): a start that
reports "Yes" stands on a cell. In the proof of Proposition 5 the starts of `S_t` stand on cells
anyway. -/
theorem encard_reportsYes_le (c : Equiv.Perm ℕ+) (D : ℤ) (t : ℕ) :
    {z : ℕ+ | report c (z + D) t = true}.encard ≤ (t - 1 : ℕ) := by
  -- the positions that report Yes at time `t` are the cells with a label below `t`
  have hcoe : Function.Injective fun n : ℕ+ => (n : ℤ) :=
    fun a b hab => by simpa using hab
  have hcells : {k : ℤ | report c k t = true} = (fun n : ℕ+ => (n : ℤ)) '' {n | (c n : ℕ) < t} := by
    ext k
    simp only [Set.mem_ofPred_eq, report, decide_eq_true_eq, Set.mem_image]
    constructor
    · rintro ⟨n, hn, hlt⟩
      exact ⟨n, hlt, hn⟩
    · rintro ⟨n, hlt, hn⟩
      exact ⟨n, hn, hlt⟩
  -- different starts stand on different cells
  have hinj : Function.Injective fun z : ℕ+ => (z : ℤ) + D :=
    fun a b hab => hcoe (add_right_cancel hab)
  calc {z : ℕ+ | report c (z + D) t = true}.encard
      = ((fun z : ℕ+ => (z : ℤ) + D) '' {z : ℕ+ | report c (z + D) t = true}).encard :=
        (hinj.encard_image _).symm
    _ ≤ {k : ℤ | report c k t = true}.encard :=
        Set.encard_le_encard (by rintro _ ⟨z, hz, rfl⟩; exact hz)
    _ = {n : ℕ+ | (c n : ℕ) < t}.encard := by rw [hcells, hcoe.encard_image]
    _ = (t - 1 : ℕ) := encard_labels_lt c t

/-- **Proposition 5 (Clock finiteness)**

> If the trolley reports "Yes" at time $t$, then $|S_t|\le t-1$; in particular $S_t$, and every
> later consistent-start set, is finite.

Formal reading: stated for any displacements `D` and reports `ρ`, of which a realized play is a
special case. Reports happen at times `t ≥ 1`, and the trolley reports "Yes" at time `t` when
`ρ t = true`. `|S_t|` is `Set.encard`, the cardinality in `ℕ∞`, so the bound also says that `S_t` is
finite. The later sets are `S_{t'}` for `t' ≥ t`, with the same `D` and `ρ`.

Proof, as in the paper: exactly `t - 1` cells carry a label below `t` (`encard_labels_lt`). Every
start of `S_t` reproduces the trolley's "Yes" at time `t`, so it stands on one of these cells, and
different starts stand on different cells (`encard_reportsYes_le`); hence `|S_t| ≤ t - 1`. Later
sets are subsets of `S_t` by monotonicity (`consistentStarts_antitone`).
-/
theorem clock_finiteness (c : Equiv.Perm ℕ+) (D : ℕ → ℤ) (ρ : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t)
    (hyes : ρ t = true) :
    (consistentStarts c D ρ t).encard ≤ (t - 1 : ℕ) ∧
      ∀ t' ≥ t, (consistentStarts c D ρ t').Finite := by
  -- every start of `S_t` reproduces the trolley's Yes at time `t`
  have hsub : consistentStarts c D ρ t ⊆ {z : ℕ+ | report c (z + D t) t = true} :=
    fun z hz => (hz t ht le_rfl).2.trans hyes
  have hcard : (consistentStarts c D ρ t).encard ≤ (t - 1 : ℕ) :=
    (Set.encard_le_encard hsub).trans (encard_reportsYes_le c (D t) t)
  exact ⟨hcard, fun t' ht' =>
    (Set.finite_of_encard_le_coe hcard).subset (consistentStarts_antitone c D ρ ht')⟩

/-- The debt `δ_t := t - D_t` of Section 4: the debt at time `t` of a sequence of moves
`d_1, d_2, … ∈ {-1, +1}` (Section 2) is the integer `t - D_t`, with `D_t = displacement d t`;
integer subtraction, with no truncation. A play is given by its moves, as in the key step of the
proof of Theorem 1 (`identityTail_reports_agree`): the debt of the play of `σ` against `x`, at a
time when it is running, is `debt (playMove c σ x) t`; conversely, the fixed walk making a given
sequence of moves follows them until its play stops, and every finite prefix is realized from a
large enough start. Section 7 uses the debt, in the appointment rule and in the proof of
Theorem 13. -/
def debt (d : ℕ → ℤˣ) (t : ℕ) : ℤ :=
  (t : ℤ) - displacement d t

/-- The facts about the debt that Section 4 states: for every sequence of moves `d` (a play is given
by its moves, as for `debt`) and every time `t`, `δ_t ≥ 0`, `δ_t` is even, and
`δ_t = 2 · #{s ∈ [1, t] | d_s = -1}`, twice the number of left steps among the first `t` moves. A
right step (`d_{t+1} = +1`) leaves the debt unchanged, a left step (`d_{t+1} = -1`) raises it by
`2`, and `t ↦ δ_t` is monotone: the debt never decreases. The paper's reasons, `|D_t| ≤ t` and
`D_t ≡ t (mod 2)`, are `abs_displacement_le` and `displacement_parity`. Section 7 uses these facts:
the appointment rule uses that the debt is even, and the proof of Theorem 13(a) that it never
decreases. -/
theorem debt_nonneg_even_monotone (d : ℕ → ℤˣ) :
    (∀ t, 0 ≤ debt d t ∧ Even (debt d t) ∧
      debt d t = 2 * (((Finset.Icc 1 t).filter fun s => d s = -1).card : ℤ)) ∧
    (∀ t, d (t + 1) = 1 → debt d (t + 1) = debt d t) ∧
    (∀ t, d (t + 1) = -1 → debt d (t + 1) = debt d t + 2) ∧
    Monotone (debt d) := by
  -- one step changes the debt by `1 - d_{t+1}`
  have hstep : ∀ t, debt d (t + 1) = debt d t + 1 - (d (t + 1) : ℤ) := by
    intro t
    unfold debt
    rw [displacement_succ]
    push_cast
    ring
  have hright : ∀ t, d (t + 1) = 1 → debt d (t + 1) = debt d t := by
    intro t h
    rw [hstep, h]
    simp
  have hleft : ∀ t, d (t + 1) = -1 → debt d (t + 1) = debt d t + 2 := by
    intro t h
    rw [hstep, h]
    simp only [Units.val_neg, Units.val_one]
    ring
  refine ⟨fun t => ⟨?_, ?_, ?_⟩, hright, hleft, ?_⟩
  · -- non-negative, since `|D_t| ≤ t`
    have h := abs_displacement_le d t
    rw [abs_le] at h
    unfold debt
    omega
  · -- even, since `D_t ≡ t (mod 2)`
    have h := displacement_parity d t
    unfold Int.ModEq at h
    unfold debt
    rw [Int.even_iff]
    omega
  · -- twice the number of left steps
    induction t with
    | zero => simp [debt, displacement_zero]
    | succ t ih =>
      rw [Finset.card_filter, Finset.sum_Icc_succ_top (by omega), ← Finset.card_filter]
      rcases Int.units_eq_one_or (d (t + 1)) with h | h
      · rw [hright t h, ih, h, ite_eq_right (by decide : (1 : ℤˣ) ≠ -1), add_zero]
      · rw [hleft t h, ih, h, ite_eq_left rfl]
        push_cast
        ring
  · -- so it never decreases
    exact monotone_nat_of_le_succ fun t => by
      rw [hstep]
      rcases units_coe_eq_one_or (d (t + 1)) with h | h <;> rw [h] <;> omega

end TrolleyRetrieval
