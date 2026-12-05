/-
Copyright (c) 2026 Pedro M. Q. Cruz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pedro M. Q. Cruz
-/
module

public import Mathlib
public import TrolleyRetrieval.RecordWalk

/-!
# Section 8 of the paper, its opening: computing from the labels, and Lemma 17

Lemma 17 (`the_guess_can_be_computed`), compared, with the Challenge's statement, and what the
algorithms of Section 8 have in common. Definition 16 (`labels`, `answer`, `Action.code`) is the
Challenge's, copied in `TrolleyRetrieval.Definitions`.

* Computability bookkeeping. Mathlib's encodings give no primitive recursive arithmetic on `ℕ+` and
  `ℤ`; the few operations the algorithms use are primitive recursive through the encodings
  (`primrec_pnat_val`, `primrec_succPNat`, `primrec_toPNat'`, `primrec_int_toNat`,
  `primrec_int_neg_toNat`, `primrec_int_sub`, `primrec_int_add`, `primrec_int_natCast`,
  `primrec_add_int_toNat`, `primrec_sub_int_toNat`). Mathlib also lacks a few general facts that
  the algorithms use: `List.range'`, and `List.all`, `List.any` and `List.find?` with a primitive
  recursive test, are primitive recursive (`primrec_list_range'`, `primrec_list_all`,
  `primrec_list_any`, `primrec_list_find?`), and a choice between two computable functions by a
  primitive recursive condition is computable (`computable_ite`).
* Definition 16's answer is the rule's value on the shortest initial segment of the labels on which
  it answers, through `sInf` (`answer_eq_of_isSome`), and a rule whose answer is a value answers on
  some segment (`exists_isSome_of_answer_eq_some`). So a rule that gives one value on every
  segment on which it answers has that value as its answer (`answer_eq_some_of_sound`), and a rule
  reads the same labels, and gives the same answer, on two permutations that agree on that segment
  (`answer_congr`). A rule can also be run on the initial segments of a longer list
  (`answerWithin`), computably when the rule is (`computable_answerWithin`): this is how one
  algorithm uses another.
* Reading the labels: the report of a start (`reportAt`), the running maximum (`runningMaxAt`),
  whether a cell is a jump record (`isJumpRecordAt`) and its height (`heightAt`), each read from a
  list of labels, with their computability.
* Lemma 17: its algorithm (`guessRule`), from the first "Yes" (`firstYes`), the candidates
  (`candidates`) and the checks of the proof (`labelsBelowRead`, `stayedOn`, `cellsRead`,
  `reproduces`), and its computability (`primrec_guessRule`); the steps of the proof: `S_t` is
  infinite while every report is "No" (`consistentStarts_infinite_of_no_yes`), and after a "Yes"
  every start of `S_t` stood on a cell with a label below the time of that "Yes"
  (`consistentStarts_subset_candidates`); the algorithm answers (`guessRule_answers`), and when it
  answers, its answer is `S_t` (`guessRule_sound`). Its statement, read as a property of an
  algorithm (`IsGuessAlgorithm`), is how Proposition 19 and Theorem 20 use it, and the lemma gives
  an algorithm with this property (`exists_isGuessAlgorithm`).
-/

@[expose] public section

namespace TrolleyRetrieval

/-! ## Computability bookkeeping -/

/-- Computability bookkeeping: a positive integer read as a natural number is primitive recursive,
through Mathlib's encoding of `ℕ+` (the code of `n` is `n - 1`). -/
theorem primrec_pnat_val : Primrec (fun n : ℕ+ => (n : ℕ)) :=
  (Primrec.succ.comp Primrec.encode).of_eq fun n => by
    change (Equiv.pnatEquivNat n).succ = (n : ℕ)
    simp

/-- Computability bookkeeping: `Nat.succPNat`, the positive integer `n + 1`, is primitive
recursive. -/
theorem primrec_succPNat : Primrec Nat.succPNat :=
  (Primrec.ofNat ℕ+).of_eq fun _ => rfl

/-- Computability bookkeeping: `Nat.toPNat'`, a natural number `n ≥ 1` read as a positive integer,
is primitive recursive. -/
theorem primrec_toPNat' : Primrec Nat.toPNat' :=
  (primrec_succPNat.comp Primrec.pred).of_eq fun n => by
    cases n with
    | zero => rfl
    | succ _ => rfl

/-- Mathlib's code of a non-negative integer `n` is `2n`. -/
theorem intEquivNat_ofNat (n : ℕ) : Equiv.intEquivNat (Int.ofNat n) = 2 * n :=
  congrFun Equiv.natSumNatEquivNat_apply (Sum.inl n)

/-- Mathlib's code of a negative integer `-(n + 1)` is `2n + 1`. -/
theorem intEquivNat_negSucc (n : ℕ) : Equiv.intEquivNat (Int.negSucc n) = 2 * n + 1 :=
  congrFun Equiv.natSumNatEquivNat_apply (Sum.inr n)

/-- Computability bookkeeping: `Int.toNat` is primitive recursive. -/
theorem primrec_int_toNat : Primrec Int.toNat :=
  (Primrec.cond Primrec.nat_bodd (Primrec.const 0) Primrec.nat_div2 |>.comp
    Primrec.encode).of_eq fun z => by
    change (bif (Equiv.intEquivNat z).bodd then 0 else (Equiv.intEquivNat z).div2) = z.toNat
    rcases z with n | n
    · rw [intEquivNat_ofNat]; simp [Nat.div2_val]
    · rw [intEquivNat_negSucc]; simp

/-- Computability bookkeeping: `z ↦ (-z).toNat` is primitive recursive. -/
theorem primrec_int_neg_toNat : Primrec fun z : ℤ => (-z).toNat :=
  (Primrec.cond Primrec.nat_bodd (Primrec.succ.comp Primrec.nat_div2) (Primrec.const 0) |>.comp
    Primrec.encode).of_eq fun z => by
    change (bif (Equiv.intEquivNat z).bodd then (Equiv.intEquivNat z).div2.succ else 0) =
      (-z).toNat
    rcases z with n | n
    · rw [intEquivNat_ofNat]; simp
    · rw [intEquivNat_negSucc]; simp [Nat.div2_val, Int.negSucc_eq]

/-- Computability bookkeeping: `(a, b) ↦ a - b`, from two natural numbers to an integer, is
primitive recursive. -/
theorem primrec_int_sub : Primrec₂ fun a b : ℕ => (a : ℤ) - b := by
  have h : Primrec₂ fun a b : ℕ => if b ≤ a then 2 * (a - b) else 2 * (b - a - 1) + 1 :=
    Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
      (Primrec.nat_double.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (Primrec.nat_double_succ.comp
        (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst) (Primrec.const 1)))
  refine ((Primrec.ofNat ℤ).comp h).of_eq fun ⟨a, b⟩ => ?_
  change Equiv.intEquivNat.symm _ = (a : ℤ) - b
  rw [Equiv.symm_apply_eq]
  dsimp only
  by_cases hab : b ≤ a
  · rw [ite_eq_left hab]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hk : ((b + k : ℕ) : ℤ) - b = Int.ofNat k := by push_cast; ring_nf; rfl
    rw [hk, intEquivNat_ofNat]
    omega
  · rw [ite_eq_right hab]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.mp hab)
    have hk : ((a : ℤ) - ((a + k + 1 : ℕ) : ℤ)) = Int.negSucc k := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [hk, intEquivNat_negSucc]
    omega

/-- Computability bookkeeping: the sum of two integers is primitive recursive, through their
positive and negative parts. -/
theorem primrec_int_add : Primrec₂ fun a b : ℤ => a + b :=
  (primrec_int_sub.comp
    (Primrec.nat_add.comp (primrec_int_toNat.comp Primrec.fst)
      (primrec_int_toNat.comp Primrec.snd))
    (Primrec.nat_add.comp (primrec_int_neg_toNat.comp Primrec.fst)
      (primrec_int_neg_toNat.comp Primrec.snd))).of_eq fun p => by dsimp only; omega

/-- Computability bookkeeping: a natural number read as an integer is primitive recursive. -/
theorem primrec_int_natCast : Primrec fun n : ℕ => (n : ℤ) :=
  (primrec_int_sub.comp Primrec.id (Primrec.const 0)).of_eq fun n => by simp

/-- Computability bookkeeping: `(a, D) ↦ (a + D).toNat`, the cell of a start `a` at the
displacement `D` (`0` off the track), is primitive recursive. -/
theorem primrec_add_int_toNat : Primrec₂ fun (a : ℕ) (D : ℤ) => ((a : ℤ) + D).toNat :=
  (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.fst (primrec_int_toNat.comp Primrec.snd))
    (primrec_int_neg_toNat.comp Primrec.snd)).of_eq fun p => by dsimp only; omega

/-- Computability bookkeeping: `(n, D) ↦ (n - D).toNat`, the start that stands on the cell `n` at
the displacement `D` (`0` if there is none), is primitive recursive. -/
theorem primrec_sub_int_toNat : Primrec₂ fun (n : ℕ) (D : ℤ) => ((n : ℤ) - D).toNat :=
  (Primrec.nat_sub.comp (Primrec.nat_add.comp Primrec.fst (primrec_int_neg_toNat.comp Primrec.snd))
    (primrec_int_toNat.comp Primrec.snd)).of_eq fun p => by dsimp only; omega

/-- Computability bookkeeping: `List.range' s n`, the list `s, s + 1, …, s + n - 1`, is primitive
recursive. -/
theorem primrec_list_range' : Primrec₂ fun s n : ℕ => List.range' s n :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
    (Primrec.nat_add.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)).of_eq fun _ =>
    List.range'_eq_map_range.symm

/-- Computability bookkeeping: `List.all` of a primitive recursive test along a primitive recursive
list is primitive recursive. -/
theorem primrec_list_all {α β : Type} [Primcodable α] [Primcodable β] {L : α → List β}
    {p : α → β → Bool} (hL : Primrec L) (hp : Primrec₂ p) : Primrec fun a => (L a).all (p a) := by
  have h : PrimrecRel fun (b : β) (a : α) => p a b = true :=
    Primrec.eq.comp (hp.comp Primrec.snd Primrec.fst) (Primrec.const true)
  have hall : PrimrecPred fun a => ∀ b ∈ L a, p a b = true :=
    (PrimrecRel.forall_mem_list h).comp hL Primrec.id
  classical
  exact hall.decide.of_eq fun a => by rw [List.all_eq, decide_eq_decide]

/-- Computability bookkeeping: `List.any` of a primitive recursive test along a primitive recursive
list is primitive recursive. -/
theorem primrec_list_any {α β : Type} [Primcodable α] [Primcodable β] {L : α → List β}
    {p : α → β → Bool} (hL : Primrec L) (hp : Primrec₂ p) : Primrec fun a => (L a).any (p a) := by
  have h : PrimrecRel fun (b : β) (a : α) => p a b = true :=
    Primrec.eq.comp (hp.comp Primrec.snd Primrec.fst) (Primrec.const true)
  have hany : PrimrecPred fun a => ∃ b ∈ L a, p a b = true :=
    (PrimrecRel.exists_mem_list h).comp hL Primrec.id
  classical
  exact hany.decide.of_eq fun a => by rw [List.any_eq, decide_eq_decide]

/-- Computability bookkeeping: `List.find?` of a primitive recursive test along a primitive
recursive list is primitive recursive: it is the head of the list filtered by the test. -/
theorem primrec_list_find? {α β : Type} [Primcodable α] [Primcodable β] {L : α → List β}
    {p : α → β → Bool} (hL : Primrec L) (hp : Primrec₂ p) :
    Primrec fun a => (L a).find? (p a) := by
  have h : PrimrecRel fun (b : β) (a : α) => p a b = true :=
    Primrec.eq.comp (hp.comp Primrec.snd Primrec.fst) (Primrec.const true)
  have hfilter : Primrec fun a => (L a).filter fun b => decide (p a b = true) :=
    (PrimrecRel.listFilter h).comp hL Primrec.id
  exact (Primrec.list_head?.comp hfilter).of_eq fun a => by
    simp only [Bool.decide_eq_true, List.head?_filter]

/-- Computability bookkeeping: a choice between two computable functions by a primitive recursive
condition is computable. -/
theorem computable_ite {α σ : Type} [Primcodable α] [Primcodable σ] {c : α → Prop}
    [DecidablePred c] {f g : α → σ} (hc : PrimrecPred c) (hf : Computable f)
    (hg : Computable g) : Computable fun a => if c a then f a else g a :=
  (Computable.cond hc.decide.to_comp hf hg).of_eq fun a => by rw [Bool.cond_decide]

/-! ## Definition 16: the labels and the answer of a rule -/

/-- The labels of the first `N` cells are `N` labels. -/
theorem length_labels (c : Equiv.Perm ℕ+) (N : ℕ) : (labels c N).length = N := by
  simp [labels]

/-- The entry `i` of the labels of the first `N` cells is the label of the cell `i + 1`. -/
theorem labels_getElem? (c : Equiv.Perm ℕ+) (N i : ℕ) :
    (labels c N)[i]? = if i < N then some (c i.succPNat) else none := by
  by_cases hi : i < N <;> simp [labels, hi]

/-- The entry `j < N` of the labels of the first `N` cells is the label of the cell `j + 1`. -/
theorem getD_labels (c : Equiv.Perm ℕ+) {N j : ℕ} (hj : j < N) (d : ℕ+) :
    (labels c N).getD j d = c j.succPNat := by
  rw [List.getD_eq_getElem?_getD, labels_getElem?, ite_eq_left hj, Option.getD_some]

/-- A label appears among the labels of the first `N` cells exactly when its cell is one of them. -/
theorem mem_labels (c : Equiv.Perm ℕ+) (N : ℕ) (a : ℕ+) :
    a ∈ labels c N ↔ (c.symm a : ℕ) ≤ N := by
  simp only [labels, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Equiv.symm_apply_apply, Nat.succPNat_coe]
    omega
  · intro h
    have hpos := (c.symm a).pos
    refine ⟨(c.symm a : ℕ) - 1, by omega, ?_⟩
    have : ((c.symm a : ℕ) - 1).succPNat = c.symm a := by
      apply PNat.eq
      rw [Nat.succPNat_coe]
      omega
    rw [this, Equiv.apply_symm_apply]

/-- The labels of the first `N' ≤ N` cells are the first `N'` of the labels of the first `N`. -/
theorem labels_take (c : Equiv.Perm ℕ+) {N' N : ℕ} (h : N' ≤ N) :
    (labels c N).take N' = labels c N' := by
  simp [labels, ← List.map_take, List.take_range, Nat.min_eq_left h]

/-- Two permutations with the same labels on the cells `1, …, N` have the same labels of the first
`N` cells. -/
theorem labels_congr {c c' : Equiv.Perm ℕ+} {N : ℕ} (h : ∀ n : ℕ+, (n : ℕ) ≤ N → c' n = c n) :
    labels c' N = labels c N := by
  unfold labels
  refine List.map_congr_left fun i hi => h _ ?_
  rw [List.mem_range] at hi
  simp only [Nat.succPNat_coe]
  omega

/-- Definition 16's answer, "the value `R_c(u) := R(u; c(1), …, c(N))` for the least such `N`":
if the rule answers `u` on some initial segment of the labels of `c`, then its answer is its value
on the shortest one, where it answers. -/
theorem answer_eq_of_isSome {U V : Type} {R : U → List ℕ+ → Option V} {c : Equiv.Perm ℕ+} {u : U}
    (h : ∃ N, (R u (labels c N)).isSome) :
    ∃ N, answer R c u = R u (labels c N) ∧ (R u (labels c N)).isSome ∧
      ∀ N' < N, R u (labels c N') = none :=
  ⟨sInf {N | (R u (labels c N)).isSome}, rfl, Nat.sInf_mem h, fun _ hN' =>
    Option.not_isSome_iff_eq_none.mp fun hs => Nat.not_lt_of_le (Nat.sInf_le hs) hN'⟩

/-- A rule whose answer is a value answers on some initial segment of the labels. -/
theorem exists_isSome_of_answer_eq_some {U V : Type} {R : U → List ℕ+ → Option V}
    {c : Equiv.Perm ℕ+} {u : U} {v : V} (h : answer R c u = some v) :
    ∃ N, (R u (labels c N)).isSome :=
  ⟨sInf {N | (R u (labels c N)).isSome}, by unfold answer at h; rw [h]; rfl⟩

/-- Definition 16's "least such `N`", for a rule that gives one value `v` on every initial segment
of the labels on which it answers: its answer is `v`. Theorem 18's reduction, Proposition 19 and
Theorem 20 use it, since their algorithms answer only once they have read the labels that they
need. -/
theorem answer_eq_some_of_sound {U V : Type} {R : U → List ℕ+ → Option V} {c : Equiv.Perm ℕ+}
    {u : U} {v : V} (h : ∃ N, (R u (labels c N)).isSome)
    (hsound : ∀ N w, R u (labels c N) = some w → w = v) : answer R c u = some v := by
  obtain ⟨N, hN, hs, -⟩ := answer_eq_of_isSome h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
  rw [hN, hw, hsound N w hw]

/-- The step "the rule reads the same labels and gives the same answer" of the proof of Theorem
18(a): if the rule answers `u` for `c` first on the labels of the first `N` cells, and `c'` has the
labels of `c` on these cells, then the answer for `c'` is the same value. -/
theorem answer_congr {U V : Type} {R : U → List ℕ+ → Option V} {c c' : Equiv.Perm ℕ+} {u : U}
    {N : ℕ} (hN : (R u (labels c N)).isSome) (hmin : ∀ N' < N, R u (labels c N') = none)
    (h : ∀ n : ℕ+, (n : ℕ) ≤ N → c' n = c n) : answer R c' u = R u (labels c N) := by
  have hl : ∀ N' ≤ N, labels c' N' = labels c N' := fun N' hN' =>
    labels_congr fun n hn => h n (hn.trans hN')
  have hS : sInf {N | (R u (labels c' N)).isSome} = N := by
    apply le_antisymm
    · exact Nat.sInf_le (show (R u (labels c' N)).isSome by rw [hl N le_rfl]; exact hN)
    · refine le_csInf ⟨N, show (R u (labels c' N)).isSome by rw [hl N le_rfl]; exact hN⟩
        fun N' hN' => ?_
      by_contra hlt
      have hlt' : N' < N := Nat.lt_of_not_le hlt
      have hN'' : (R u (labels c' N')).isSome := hN'
      rw [hl N' hlt'.le, hmin N' hlt'] at hN''
      simp at hN''
  unfold answer
  rw [hS, hl N le_rfl]

/-- The first value that `f` gives among `f 0, f 1, …, f (n - 1)`, and `none` if it gives none: the
search of `answerWithin`. -/
def firstSome {V : Type} (f : ℕ → Option V) : ℕ → Option V
  | 0 => none
  | n + 1 => firstSome f n <|> f n

/-- The search `firstSome` finds the value `v` among the first `n` exactly when some `N < n` gives
`v` and every smaller one gives `none`. -/
theorem firstSome_eq_some {V : Type} (f : ℕ → Option V) (n : ℕ) (v : V) :
    firstSome f n = some v ↔ ∃ N < n, f N = some v ∧ ∀ N' < N, f N' = none := by
  induction n generalizing v with
  | zero => simp [firstSome]
  | succ n ih =>
    rw [firstSome]
    rcases hacc : firstSome f n with _ | w
    · -- nothing was found before `n`: every `N' < n` gives `none`
      have hnone : ∀ N' < n, f N' = none := by
        intro N' hN'
        rcases hf : f N' with _ | w
        · rfl
        · exfalso
          -- the first `N` that gives a value, at most `N'`, would have been found
          classical
          have hex : ∃ N, f N ≠ none := ⟨N', by rw [hf]; exact Option.some_ne_none w⟩
          obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.mp (Nat.find_spec hex)
          have h := (ih w').mpr ⟨Nat.find hex,
            lt_of_le_of_lt (Nat.find_min' hex (by rw [hf]; exact Option.some_ne_none w)) hN', hw',
            fun N'' hN'' => not_not.mp (Nat.find_min hex hN'')⟩
          rw [hacc] at h
          cases h
      show (Option.orElse none fun _ => f n) = some v ↔ _
      rw [Option.orElse_none]
      constructor
      · intro h
        exact ⟨n, Nat.lt_succ_self n, h, hnone⟩
      · rintro ⟨N, hN, hfN, hmin⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hN with hlt | rfl
        · rw [hnone N hlt] at hfN
          cases hfN
        · exact hfN
    · -- the value `w` was found before `n`, and the search keeps it
      show (Option.orElse (some w) fun _ => f n) = some v ↔ _
      rw [Option.orElse_some, Option.some.injEq]
      obtain ⟨N, hN, hfN, hmin⟩ := (ih w).mp hacc
      constructor
      · rintro rfl
        exact ⟨N, Nat.lt_succ_of_lt hN, hfN, hmin⟩
      · rintro ⟨N', hN', hfN', hmin'⟩
        rcases lt_trichotomy N N' with hlt | rfl | hgt
        · rw [hmin' N hlt] at hfN
          cases hfN
        · rw [hfN] at hfN'
          exact Option.some.inj hfN'
        · rw [hmin N' hgt] at hfN'
          cases hfN'

/-- The rule `R` run on the initial segments of a list `ℓ` of labels, the shortest first: its value
on the first segment `ℓ_1, …, ℓ_N`, `N ≤ length ℓ`, on which it answers, and `none` if it answers
on none (Definition 16). On the labels of a permutation this is the answer of `R` once the list is
long enough (`answerWithin_labels`), so that one algorithm can use another: Theorem 18's reduction
from records to moves, and Theorem 20's use of Lemma 17. -/
def answerWithin {U V : Type} (R : U → List ℕ+ → Option V) (u : U) (ℓ : List ℕ+) : Option V :=
  firstSome (fun N => R u (ℓ.take N)) (ℓ.length + 1)

/-- `answerWithin` on the labels of a permutation is the rule's answer: `answerWithin R u ℓ`, for
`ℓ` the labels of the first `L` cells, gives `v` exactly when the rule answers `u` first on the
labels of some `N ≤ L` cells, with the value `v`. -/
theorem answerWithin_labels {U V : Type} (R : U → List ℕ+ → Option V) (c : Equiv.Perm ℕ+) (u : U)
    (L : ℕ) (v : V) :
    answerWithin R u (labels c L) = some v ↔
      ∃ N ≤ L, R u (labels c N) = some v ∧ ∀ N' < N, R u (labels c N') = none := by
  unfold answerWithin
  rw [firstSome_eq_some, length_labels]
  constructor
  · rintro ⟨N, hN, hv, hmin⟩
    rw [labels_take c (show N ≤ L by omega)] at hv
    exact ⟨N, by omega, hv, fun N' hN' => by
      have := hmin N' hN'; rwa [labels_take c (show N' ≤ L by omega)] at this⟩
  · rintro ⟨N, hN, hv, hmin⟩
    refine ⟨N, by omega, by rw [labels_take c hN]; exact hv, fun N' hN' => ?_⟩
    rw [labels_take c (show N' ≤ L by omega)]
    exact hmin N' hN'

/-- A value that `answerWithin` finds on the labels of `c` is the rule's answer for `c`. -/
theorem answer_eq_of_answerWithin {U V : Type} {R : U → List ℕ+ → Option V} {c : Equiv.Perm ℕ+}
    {u : U} {L : ℕ} {v : V} (h : answerWithin R u (labels c L) = some v) :
    answer R c u = some v := by
  obtain ⟨N, -, hv, hmin⟩ := (answerWithin_labels R c u L v).mp h
  rw [answer_congr (by rw [hv]; rfl) hmin fun _ _ => rfl, hv]

/-- `answerWithin` finds the rule's answer on the labels of every `L` at least the length of the
shortest segment on which the rule answers. -/
theorem answerWithin_labels_of_le {U V : Type} {R : U → List ℕ+ → Option V} {c : Equiv.Perm ℕ+}
    {u : U} {N L : ℕ} {v : V} (hv : R u (labels c N) = some v)
    (hmin : ∀ N' < N, R u (labels c N') = none) (hL : N ≤ L) :
    answerWithin R u (labels c L) = some v :=
  (answerWithin_labels R c u L v).mpr ⟨N, hL, hv, hmin⟩

/-- Computability bookkeeping: a rule run on initial segments is computable when the rule is (a
bounded search over the lengths `N ≤ length ℓ`). -/
theorem computable_answerWithin {U V : Type} [Primcodable U] [Primcodable V]
    {R : U → List ℕ+ → Option V} (hR : Computable₂ R) : Computable₂ (answerWithin R) := by
  have hh : Computable₂ fun (a : U × List ℕ+) (p : ℕ × Option V) => p.2 <|> R a.1 (a.2.take p.1) :=
    Primrec.option_orElse.to_comp.comp (Computable.snd.comp Computable.snd)
      (hR.comp (Computable.fst.comp Computable.fst)
        (Primrec.list_take.to_comp.comp (Computable.fst.comp Computable.snd)
          (Computable.snd.comp Computable.fst)))
  have hrec : ∀ (f : ℕ → Option V) (n : ℕ),
      firstSome f n = (n.rec none fun N acc => acc <|> f N : Option V) := by
    intro f n
    induction n with
    | zero => rfl
    | succ n ih => rw [firstSome, ih]
  exact (Computable.nat_rec (Computable.succ.comp (Computable.list_length.comp Computable.snd))
    (Computable.const none) hh).of_eq fun p => by unfold answerWithin; rw [hrec]

/-! ## Reading the labels -/

/-- The report at time `s` of a start standing at the position `k`, read from a list `ℓ` of labels:
`false` off the track (`k ≤ 0`), as `report`; at a cell `k ≥ 1` of the list, whether its label `ℓ_k`
is below `s`; and `none`, a request for more labels, at a cell beyond the list. -/
def reportAt (ℓ : List ℕ+) (k : ℤ) (s : ℕ) : Option Bool :=
  if k ≤ 0 then some false else ℓ[k.toNat - 1]?.map fun v : ℕ+ => decide ((v : ℕ) < s)

/-- Read from the labels of the first `N` cells, the report at a position `k ≤ N` is `report`, and a
position beyond `N` asks for more labels. -/
theorem reportAt_labels (c : Equiv.Perm ℕ+) (N : ℕ) (k : ℤ) (s : ℕ) :
    reportAt (labels c N) k s = if k ≤ N then some (report c k s) else none := by
  unfold reportAt
  by_cases hk : k ≤ 0
  · rw [ite_eq_left hk, ite_eq_left (by omega)]
    congr 1
    unfold report
    rw [eq_comm, decide_eq_false_iff_not]
    rintro ⟨n, hn, -⟩
    have := n.pos
    omega
  · rw [ite_eq_right hk]
    obtain ⟨n, rfl⟩ := exists_pnat_of_one_le (show 1 ≤ k by omega)
    have hn : ((n : ℤ)).toNat - 1 = (n : ℕ) - 1 := by simp
    rw [hn, labels_getElem?, report_coe]
    have hsucc : ((n : ℕ) - 1).succPNat = n := by
      apply PNat.eq
      simp only [Nat.succPNat_coe]
      have := n.pos
      omega
    by_cases hnN : (n : ℕ) ≤ N
    · rw [ite_eq_left (show (n : ℕ) - 1 < N by have := n.pos; omega),
        ite_eq_left (show (n : ℤ) ≤ N by exact_mod_cast hnN)]
      simp [hsucc]
    · rw [ite_eq_right (show ¬ ((n : ℕ) - 1 < N) by omega),
        ite_eq_right (show ¬ ((n : ℤ) ≤ N) by exact_mod_cast hnN)]
      simp

/-- Computability bookkeeping: reading a report from a list of labels is primitive recursive. -/
theorem primrec_reportAt : Primrec fun p : List ℕ+ × ℤ × ℕ => reportAt p.1 p.2.1 p.2.2 := by
  have hk : PrimrecPred fun p : List ℕ+ × ℤ × ℕ => p.2.1 ≤ 0 :=
    (Primrec.eq.comp (primrec_int_toNat.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const 0)).of_eq fun p => by omega
  refine Primrec.ite hk (Primrec.const (some false)) ?_
  refine Primrec.option_map (Primrec.list_getElem?.comp Primrec.fst
    (Primrec.nat_sub.comp (primrec_int_toNat.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const 1))) ?_
  exact (PrimrecRel.decide Primrec.nat_lt).comp₂ (primrec_pnat_val.comp₂ Primrec₂.right)
    (Primrec.snd.comp₂ (Primrec.snd.comp₂ Primrec₂.left))

/-- The running maximum `M_n` read from a list `ℓ` of labels: the largest of its first `n` labels
(`0` for `n = 0`). -/
def runningMaxAt (ℓ : List ℕ+) (n : ℕ) : ℕ :=
  ((ℓ.take n).map PNat.val).foldl max 0

/-- Read from the labels of the first `N` cells, the running maximum `M_n`, `n ≤ N`, is
`runningMax`: one more label at a time, `M_{n+1} = max(M_n, c(n + 1))` (`runningMax_succ`). -/
theorem runningMaxAt_labels (c : Equiv.Perm ℕ+) {N n : ℕ} (h : n ≤ N) :
    runningMaxAt (labels c N) n = runningMax c n := by
  rw [runningMaxAt, labels_take c h]
  clear h
  induction n with
  | zero => simp [labels, runningMax]
  | succ n ih =>
    have hl : labels c (n + 1) = labels c n ++ [c n.succPNat] := by simp [labels, List.range_succ]
    rw [hl, List.map_append, List.foldl_append, ih, runningMax_succ]
    rfl

/-- Whether the cell `q` is a jump record, read from a list `ℓ` of labels that holds the cells
`1, …, q`: its label is at least `M_{q-1} + 2` (equation (1)). -/
def isJumpRecordAt (ℓ : List ℕ+) (q : ℕ) : Bool :=
  decide (runningMaxAt ℓ (q - 1) + 2 ≤ ((ℓ.getD (q - 1) 1 : ℕ+) : ℕ))

/-- Read from the labels of the first `N` cells, whether a cell `1 ≤ q ≤ N` is a jump record: the
labels of the cells `1, …, q` give `M_{q-1}`, and with it equation (1). -/
theorem isJumpRecordAt_labels (c : Equiv.Perm ℕ+) {N q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    isJumpRecordAt (labels c N) q = true ↔ IsJumpRecord c q.toPNat' := by
  have hcell : (q - 1).succPNat = q.toPNat' :=
    PNat.eq (by rw [Nat.succPNat_coe, PNat.toPNat'_coe (show 0 < q by omega)]; omega)
  rw [isJumpRecordAt, decide_eq_true_iff, runningMaxAt_labels c (show q - 1 ≤ N by omega),
    getD_labels c (show q - 1 < N by omega), hcell, IsJumpRecord,
    PNat.toPNat'_coe (show 0 < q by omega)]

/-- The height `c(q) - q` of the cell `q`, read from a list `ℓ` of labels that holds the cells
`1, …, q`, as a natural number (`0` when the label is below the cell; a jump record has positive
height, Lemma 6). -/
def heightAt (ℓ : List ℕ+) (q : ℕ) : ℕ :=
  ((ℓ.getD (q - 1) 1 : ℕ+) : ℕ) - q

/-- Read from the labels of the first `N` cells, the height of a cell `1 ≤ q ≤ N`. -/
theorem heightAt_labels (c : Equiv.Perm ℕ+) {N q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N) :
    heightAt (labels c N) q = (height c q.toPNat').toNat := by
  have hcell : (q - 1).succPNat = q.toPNat' :=
    PNat.eq (by rw [Nat.succPNat_coe, PNat.toPNat'_coe (show 0 < q by omega)]; omega)
  rw [heightAt, getD_labels c (show q - 1 < N by omega), hcell, height,
    PNat.toPNat'_coe (show 0 < q by omega)]
  omega

/-- Computability bookkeeping: the running maximum read from a list of labels is primitive
recursive. -/
theorem primrec_runningMaxAt : Primrec₂ runningMaxAt :=
  (Primrec.list_foldl (Primrec.list_map (Primrec.list_take.comp Primrec.snd Primrec.fst)
    (primrec_pnat_val.comp₂ Primrec₂.right)) (Primrec.const 0)
    (Primrec.nat_max.comp₂ (Primrec.fst.comp₂ Primrec₂.right)
      (Primrec.snd.comp₂ Primrec₂.right))).of_eq fun _ => rfl

/-- Computability bookkeeping: whether a cell is a jump record, read from a list of labels, is
primitive recursive. -/
theorem primrec_isJumpRecordAt : Primrec₂ isJumpRecordAt :=
  (PrimrecPred.decide (Primrec.nat_le.comp
    (Primrec.nat_add.comp (primrec_runningMaxAt.comp Primrec.fst
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))) (Primrec.const 2))
    (primrec_pnat_val.comp ((Primrec.list_getD 1).comp Primrec.fst
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))))).of_eq fun _ => rfl

/-- Computability bookkeeping: the height of a cell, read from a list of labels, is primitive
recursive. -/
theorem primrec_heightAt : Primrec₂ heightAt :=
  Primrec.nat_sub.comp (primrec_pnat_val.comp ((Primrec.list_getD 1).comp Primrec.fst
    (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))) Primrec.snd

/-! ## Lemma 17: the guess can be computed -/

/-- The entry for the time `s ≥ 1` of Lemma 17's input, the list of the pairs `(D_s, ρ_s)` for
`s = 1, …, t`: the displacement `D_s` and the report `ρ_s`. Beyond the list it is `(0, false)`, on
which no compared statement relies. -/
def inputAt (u : List (ℤ × Bool)) (s : ℕ) : ℤ × Bool :=
  u.getD (s - 1) (0, false)

/-- Lemma 17's `S_t`, through `unzip` in the Challenge, is the consistent-start set of the
displacements and the reports of the input's entries. -/
theorem consistentStartsOfHistory_unzip (c : Equiv.Perm ℕ+) (u : List (ℤ × Bool)) :
    consistentStartsOfHistory c (fun s => u.unzip.1.getD (s - 1) 0) u.unzip.2 =
      consistentStarts c (fun s => (inputAt u s).1) (fun s => (inputAt u s).2) u.length := by
  unfold consistentStartsOfHistory inputAt
  have h1 : ∀ s, u.unzip.1.getD (s - 1) 0 = (u.getD (s - 1) (0, false)).1 := fun s => by
    rw [List.unzip_fst]
    cases h : u[s - 1]? <;> simp [List.getD_eq_getElem?_getD, h]
  have h2 : ∀ s, u.unzip.2.getD (s - 1) false = (u.getD (s - 1) (0, false)).2 := fun s => by
    rw [List.unzip_snd]
    cases h : u[s - 1]? <;> simp [List.getD_eq_getElem?_getD, h]
  have h3 : u.unzip.2.length = u.length := by rw [List.unzip_snd, List.length_map]
  rw [h3]
  exact consistentStarts_congr fun s _ _ => ⟨h1 s, h2 s⟩

/-- The index of the first "Yes" of Lemma 17's input: the first "Yes" comes at the time
`firstYes u + 1`, and `firstYes u` is the length `t` of the input when every report is "No". -/
def firstYes (u : List (ℤ × Bool)) : ℕ :=
  (u.map Prod.snd).idxOf true

/-- The first step of the proof of Lemma 17: if every report is "No", then `S_t` is infinite. A
start `z` leaves `S` only at a time `s ≤ t` where it reports "Yes", standing on one of the `s - 1`
cells with a label below `s` (`encard_reportsYes_le`), or where it falls off the cliff,
`z + D_s ≤ 0`; for each `s` only finitely many starts do either, and all the others stay. -/
theorem consistentStarts_infinite_of_no_yes (c : Equiv.Perm ℕ+) (D : ℕ → ℤ) (ρ : ℕ → Bool) (t : ℕ)
    (hno : ∀ s, 1 ≤ s → s ≤ t → ρ s = false) : (consistentStarts c D ρ t).Infinite := by
  -- the starts that leave `S` up to time `t` are finitely many
  have hsub : (consistentStarts c D ρ t)ᶜ ⊆ ⋃ s ∈ Finset.Icc 1 t,
      ({z : ℕ+ | (z : ℤ) + D s ≤ 0} ∪ {z : ℕ+ | report c (z + D s) s = true}) := by
    intro z hz
    change ¬ ∀ s, 1 ≤ s → s ≤ t → 1 ≤ (z : ℤ) + D s ∧ report c (z + D s) s = ρ s at hz
    push Not at hz
    obtain ⟨s, hs1, hst, hs⟩ := hz
    simp only [Set.mem_iUnion, Finset.mem_Icc]
    refine ⟨s, ⟨hs1, hst⟩, ?_⟩
    by_cases hon : 1 ≤ (z : ℤ) + D s
    · right
      have := hs hon
      rw [hno s hs1 hst] at this
      simpa using this
    · left
      change (z : ℤ) + D s ≤ 0
      omega
  have hfin : (consistentStarts c D ρ t)ᶜ.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun s _ => ?_) hsub
    refine Set.Finite.union ?_ (Set.finite_of_encard_le_coe (encard_reportsYes_le c (D s) s))
    refine (Set.Finite.preimage (f := ((↑) : ℕ+ → ℕ)) (fun a _ b _ hab => PNat.coe_injective hab)
      (Set.finite_le_nat (-D s).toNat)).subset fun z hz => ?_
    change (z : ℕ) ≤ (-D s).toNat
    change (z : ℤ) + D s ≤ 0 at hz
    omega
  exact Set.infinite_of_finite_compl hfin

/-- The second step of the proof of Lemma 17: if the trolley reported "Yes" at a time `s ≤ t`, every
start of `S_t` reported "Yes" at `s`, so it stood then on a cell with a label below `s`. -/
theorem consistentStarts_subset_candidates {c : Equiv.Perm ℕ+} {D : ℕ → ℤ} {ρ : ℕ → Bool} {t s : ℕ}
    (hs1 : 1 ≤ s) (hst : s ≤ t) (hyes : ρ s = true) {z : ℕ+}
    (hz : z ∈ consistentStarts c D ρ t) :
    ∃ n : ℕ+, (n : ℤ) = z + D s ∧ (c n : ℕ) < s := by
  obtain ⟨hon, hrep⟩ := hz s hs1 hst
  obtain ⟨n, hn⟩ := exists_pnat_of_one_le hon
  rw [hyes, ← hn, report_coe] at hrep
  exact ⟨n, hn, of_decide_eq_true hrep⟩

/-- The labels `1, …, s - 1` have all appeared in the list `ℓ` (the proof of Lemma 17: "The
algorithm asks for longer lists until the labels `1, …, s - 1` have all appeared"). -/
def labelsBelowRead (ℓ : List ℕ+) (s : ℕ) : Bool :=
  decide (∀ v ∈ List.range (s - 1), v + 1 ∈ ℓ.map PNat.val)

/-- The candidates of the proof of Lemma 17, read from a list `ℓ` of labels: the starts
`z = n - D_s ≥ 1` of the cells `n` of the list with a label `ℓ_n < s`, in the order of the cells. -/
def candidates (ℓ : List ℕ+) (s : ℕ) (Ds : ℤ) : List ℕ :=
  (List.range ℓ.length).filterMap fun j =>
    if ((ℓ.getD j 1 : ℕ+) : ℕ) < s ∧ 1 ≤ ((j + 1 : ℕ) : ℤ) - Ds then
      some (((j + 1 : ℕ) : ℤ) - Ds).toNat
    else none

/-- The candidate `z` stayed on the track: `z + D_r ≥ 1` for every `r ≤ t`. -/
def stayedOn (u : List (ℤ × Bool)) (z : ℕ) : Bool :=
  decide (∀ r ∈ List.range u.length, 1 ≤ (z : ℤ) + (inputAt u (r + 1)).1)

/-- The positions `z + D_1, …, z + D_t` of the candidate `z`, read through `toNat`, are at most the
length of `ℓ`: for a candidate that stayed on the track (`stayedOn`), its cells are all in the list
`ℓ`. -/
def cellsRead (u : List (ℤ × Bool)) (ℓ : List ℕ+) (z : ℕ) : Bool :=
  decide (∀ r ∈ List.range u.length, ((z : ℤ) + (inputAt u (r + 1)).1).toNat ≤ ℓ.length)

/-- The candidate `z` reproduced every report, its reports read from `ℓ`. -/
def reproduces (u : List (ℤ × Bool)) (ℓ : List ℕ+) (z : ℕ) : Bool :=
  decide (∀ r ∈ List.range u.length,
    reportAt ℓ ((z : ℤ) + (inputAt u (r + 1)).1) (r + 1) = some (inputAt u (r + 1)).2)

/-- The algorithm of the proof of Lemma 17, a rule (Definition 16) from Lemma 17's input, the pairs
`(D_s, ρ_s)` for `s = 1, …, t`, to the answers about `S_t`: `none` is the request "more",
`some none` says that `S_t` is infinite, and `some (some l)` lists the elements of `S_t` in
increasing order. If every report is "No", it says "infinite" without reading a label. Otherwise,
with `s` the time of the first "Yes", it asks for more labels until the labels `1, …, s - 1` have
all appeared, and until it can read the cells `z + D_1, …, z + D_t` of every candidate `z` that
stayed on the track; it then returns the candidates that stayed on the track and reproduced every
report. -/
def guessRule (u : List (ℤ × Bool)) (ℓ : List ℕ+) : Option (Option (List ℕ+)) :=
  if firstYes u = u.length then some none
  else
    let cands := candidates ℓ (firstYes u + 1) (inputAt u (firstYes u + 1)).1
    if labelsBelowRead ℓ (firstYes u + 1) = true ∧
        ∀ z ∈ cands, stayedOn u z = true → cellsRead u ℓ z = true then
      some (some ((cands.filter fun z => stayedOn u z && reproduces u ℓ z).map Nat.toPNat'))
    else none

/-- Computability bookkeeping: the entries of Lemma 17's input are primitive recursive. -/
theorem primrec_inputAt : Primrec₂ inputAt :=
  (Primrec.list_getD (0, false)).comp Primrec.fst
    (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))

/-- Computability bookkeeping: the index of the first "Yes" is primitive recursive. -/
theorem primrec_firstYes : Primrec firstYes :=
  Primrec.list_idxOf.comp (Primrec.const true)
    (Primrec.list_map Primrec.id (Primrec.snd.comp₂ Primrec₂.right))

/-- Computability bookkeeping: "the labels `1, …, s - 1` have all appeared" is primitive
recursive. -/
theorem primrec_labelsBelowRead : Primrec₂ labelsBelowRead := by
  have hmem : PrimrecRel fun (v : ℕ) (p : List ℕ+ × ℕ) => v + 1 ∈ p.1.map PNat.val :=
    ((PrimrecRel.exists_mem_list (R := fun (a b : ℕ) => a = b) Primrec.eq).comp
      (Primrec.list_map (Primrec.fst.comp Primrec.snd) (primrec_pnat_val.comp₂ Primrec₂.right))
      (Primrec.succ.comp Primrec.fst)).of_eq fun _ => by simp
  exact (PrimrecPred.decide ((PrimrecRel.forall_mem_list hmem).comp
    (Primrec.list_range.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
    Primrec.id)).of_eq fun _ => rfl

/-- Computability bookkeeping: the candidates are primitive recursive. -/
theorem primrec_candidates : Primrec fun p : List ℕ+ × ℕ × ℤ => candidates p.1 p.2.1 p.2.2 := by
  have hcond : PrimrecRel fun (p : List ℕ+ × ℕ × ℤ) (j : ℕ) =>
      ((p.1.getD j 1 : ℕ+) : ℕ) < p.2.1 ∧ 1 ≤ ((j + 1 : ℕ) : ℤ) - p.2.2 := by
    refine PrimrecPred.and ?_ ?_
    · exact Primrec.nat_lt.comp
        (primrec_pnat_val.comp ((Primrec.list_getD 1).comp (Primrec.fst.comp Primrec.fst)
          Primrec.snd)) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    · exact (Primrec.nat_le.comp (Primrec.const 1)
        (primrec_sub_int_toNat.comp (Primrec.succ.comp Primrec.snd)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).of_eq fun _ => by omega
  exact Primrec.listFilterMap (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.ite hcond (Primrec.option_some.comp (primrec_sub_int_toNat.comp
      (Primrec.succ.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.const none))

/-- Computability bookkeeping: whether a candidate stayed on the track is primitive recursive. -/
theorem primrec_stayedOn : Primrec₂ stayedOn := by
  have h : PrimrecRel fun (r : ℕ) (p : List (ℤ × Bool) × ℕ) =>
      1 ≤ (p.2 : ℤ) + (inputAt p.1 (r + 1)).1 :=
    (Primrec.nat_le.comp (Primrec.const 1) (primrec_add_int_toNat.comp
      (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp (primrec_inputAt.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp Primrec.fst))))).of_eq
      fun _ => by dsimp only; simp only [Nat.succ_eq_add_one]; omega
  exact (PrimrecPred.decide ((PrimrecRel.forall_mem_list h).comp
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) Primrec.id)).of_eq fun _ => rfl

/-- Computability bookkeeping: `cellsRead` is primitive recursive. -/
theorem primrec_cellsRead :
    Primrec fun p : (List (ℤ × Bool) × List ℕ+) × ℕ => cellsRead p.1.1 p.1.2 p.2 := by
  have h : PrimrecRel fun (r : ℕ) (p : (List (ℤ × Bool) × List ℕ+) × ℕ) =>
      ((p.2 : ℤ) + (inputAt p.1.1 (r + 1)).1).toNat ≤ p.1.2.length :=
    Primrec.nat_le.comp (primrec_add_int_toNat.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp (primrec_inputAt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))))
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  exact (PrimrecPred.decide ((PrimrecRel.forall_mem_list h).comp
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
    Primrec.id)).of_eq fun _ => rfl

/-- Computability bookkeeping: whether a candidate reproduced every report is primitive
recursive. -/
theorem primrec_reproduces :
    Primrec fun p : (List (ℤ × Bool) × List ℕ+) × ℕ => reproduces p.1.1 p.1.2 p.2 := by
  have hentry :
      Primrec fun q : ℕ × ((List (ℤ × Bool) × List ℕ+) × ℕ) => inputAt q.2.1.1 (q.1 + 1) :=
    primrec_inputAt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.succ.comp Primrec.fst)
  have h : PrimrecRel fun (r : ℕ) (p : (List (ℤ × Bool) × List ℕ+) × ℕ) =>
      reportAt p.1.2 ((p.2 : ℤ) + (inputAt p.1.1 (r + 1)).1) (r + 1) =
        some (inputAt p.1.1 (r + 1)).2 := by
    refine Primrec.eq.comp (primrec_reportAt.comp (Primrec.pair
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.pair ?_
        (Primrec.succ.comp Primrec.fst)))) (Primrec.option_some.comp (Primrec.snd.comp hentry))
    exact (primrec_int_sub.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (primrec_int_toNat.comp (Primrec.fst.comp hentry)))
      (primrec_int_neg_toNat.comp (Primrec.fst.comp hentry))).of_eq fun _ => by omega
  exact (PrimrecPred.decide ((PrimrecRel.forall_mem_list h).comp
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)))
    Primrec.id)).of_eq fun _ => rfl

/-- Computability bookkeeping: the algorithm of the proof of Lemma 17 is computable, as the lemma's
"There is an algorithm" says. The proof does not write this: each step it describes (the first
"Yes", the labels below it, the candidates, the track, the cells read, the reports) is a primitive
recursive operation on finite lists, and Mathlib's combinators compose them. -/
theorem primrec_guessRule : Primrec₂ guessRule := by
  -- the time of the first "Yes", and the candidates
  have hs : Primrec fun p : List (ℤ × Bool) × List ℕ+ => firstYes p.1 + 1 :=
    Primrec.succ.comp (primrec_firstYes.comp Primrec.fst)
  have hcands : Primrec fun p : List (ℤ × Bool) × List ℕ+ =>
      candidates p.2 (firstYes p.1 + 1) (inputAt p.1 (firstYes p.1 + 1)).1 :=
    primrec_candidates.comp (Primrec.pair Primrec.snd (Primrec.pair hs
      (Primrec.fst.comp (primrec_inputAt.comp Primrec.fst hs))))
  -- the checks before answering
  have hcheck : PrimrecPred fun p : List (ℤ × Bool) × List ℕ+ =>
      labelsBelowRead p.2 (firstYes p.1 + 1) = true ∧
        ∀ z ∈ candidates p.2 (firstYes p.1 + 1) (inputAt p.1 (firstYes p.1 + 1)).1,
          stayedOn p.1 z = true → cellsRead p.1 p.2 z = true := by
    refine PrimrecPred.and (Primrec.eq.comp (primrec_labelsBelowRead.comp Primrec.snd hs)
      (Primrec.const true)) ?_
    have himp : PrimrecRel fun (z : ℕ) (p : List (ℤ × Bool) × List ℕ+) =>
        stayedOn p.1 z = true → cellsRead p.1 p.2 z = true :=
      (Primrec.eq.comp (Primrec.or.comp (Primrec.not.comp
        (primrec_stayedOn.comp (Primrec.fst.comp Primrec.snd) Primrec.fst))
        (primrec_cellsRead.comp (Primrec.pair Primrec.snd Primrec.fst))) (Primrec.const true)).of_eq
        fun _ => by simp [imp_iff_not_or]
    exact (PrimrecRel.forall_mem_list himp).comp hcands Primrec.id
  -- the answer: the candidates that stayed on the track and reproduced every report
  have hfilter : Primrec fun p : List (ℤ × Bool) × List ℕ+ =>
      ((candidates p.2 (firstYes p.1 + 1) (inputAt p.1 (firstYes p.1 + 1)).1).filter
        fun z => stayedOn p.1 z && reproduces p.1 p.2 z).map Nat.toPNat' := by
    have hkeep : PrimrecRel fun (z : ℕ) (p : List (ℤ × Bool) × List ℕ+) =>
        (stayedOn p.1 z && reproduces p.1 p.2 z) = true :=
      Primrec.eq.comp (Primrec.and.comp
        (primrec_stayedOn.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (primrec_reproduces.comp (Primrec.pair Primrec.snd Primrec.fst))) (Primrec.const true)
    exact Primrec.list_map ((PrimrecRel.listFilter hkeep).comp hcands Primrec.id |>.of_eq
      fun _ => by simp) (primrec_toPNat'.comp₂ Primrec₂.right)
  exact Primrec.ite (Primrec.eq.comp (primrec_firstYes.comp Primrec.fst)
    (Primrec.list_length.comp Primrec.fst)) (Primrec.const (some none))
    (Primrec.ite hcheck (Primrec.option_some.comp (Primrec.option_some.comp hfilter))
      (Primrec.const none))

/-- The index of the first "Yes" is at most the length of the input. -/
theorem firstYes_le (u : List (ℤ × Bool)) : firstYes u ≤ u.length := by
  unfold firstYes
  simpa using List.idxOf_le_length (a := true) (l := u.map Prod.snd)

/-- The entry for a time `1 ≤ s ≤ t` of Lemma 17's input is its pair `s`. -/
theorem inputAt_of_le {u : List (ℤ × Bool)} {s : ℕ} (hs1 : 1 ≤ s) (hst : s ≤ u.length) :
    inputAt u s = u[s - 1] := by
  rw [inputAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]

/-- If `firstYes u` is the length of the input, every report of the input is "No". -/
theorem report_eq_false_of_firstYes {u : List (ℤ × Bool)} (h : firstYes u = u.length) :
    ∀ s, 1 ≤ s → s ≤ u.length → (inputAt u s).2 = false := by
  intro s hs1 hst
  have hnot : true ∉ u.map Prod.snd := by
    rw [← List.idxOf_eq_length_iff, List.length_map]
    exact h
  rw [inputAt_of_le hs1 hst]
  by_contra hne
  rw [Bool.not_eq_false] at hne
  exact hnot (List.mem_map.mpr ⟨u[s - 1], List.getElem_mem _, hne⟩)

/-- Otherwise the report at the time `firstYes u + 1` is "Yes". -/
theorem report_firstYes {u : List (ℤ × Bool)} (h : firstYes u < u.length) :
    (inputAt u (firstYes u + 1)).2 = true := by
  have hlt : (u.map Prod.snd).idxOf true < (u.map Prod.snd).length := by
    rw [List.length_map]
    exact h
  have := List.getElem_idxOf hlt
  show (u.getD (firstYes u) (0, false)).2 = true
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  rw [List.getElem_map] at this
  exact this

/-- What an entry of the candidates' list is: a start `z = (j + 1) - D_s ≥ 1`, for a cell
`j + 1`. -/
theorem candidate_spec {ℓ : List ℕ+} {s : ℕ} {Ds : ℤ} {j x : ℕ}
    (hx : (if ((ℓ.getD j 1 : ℕ+) : ℕ) < s ∧ 1 ≤ ((j + 1 : ℕ) : ℤ) - Ds then
      some (((j + 1 : ℕ) : ℤ) - Ds).toNat else none) = some x) :
    ((ℓ.getD j 1 : ℕ+) : ℕ) < s ∧ 1 ≤ ((j + 1 : ℕ) : ℤ) - Ds ∧
      x = (((j + 1 : ℕ) : ℤ) - Ds).toNat := by
  split_ifs at hx with h
  exact ⟨h.1, h.2, (Option.some.inj hx).symm⟩

/-- The candidates are starts, `z ≥ 1`. -/
theorem one_le_of_mem_candidates {ℓ : List ℕ+} {s : ℕ} {Ds : ℤ} {z : ℕ}
    (hz : z ∈ candidates ℓ s Ds) : 1 ≤ z := by
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hz
  obtain ⟨-, h1, rfl⟩ := candidate_spec hj
  omega

/-- The candidates come in increasing order: they come in the order of their cells, and the start
`n - D_s` of a cell `n` increases with `n`. -/
theorem candidates_sorted (ℓ : List ℕ+) (s : ℕ) (Ds : ℤ) :
    (candidates ℓ s Ds).Pairwise (· < ·) := by
  unfold candidates
  refine List.Pairwise.filterMap _ ?_ List.pairwise_lt_range
  intro j j' hjj' b hb b' hb'
  obtain ⟨-, h1, rfl⟩ := candidate_spec hb
  obtain ⟨-, h2, rfl⟩ := candidate_spec hb'
  omega

/-- The candidates read from the labels of the first `N` cells (the proof of Lemma 17: "This gives
the cells `n` with `c(n) < s`, and with them the finitely many candidate starts `z = n - D_s ≥ 1`"):
the starts `z = n - D_s ≥ 1` of the cells `n ≤ N` with a label below `s`. -/
theorem mem_candidates_labels (c : Equiv.Perm ℕ+) (N s : ℕ) (Ds : ℤ) (z : ℕ) :
    z ∈ candidates (labels c N) s Ds ↔
      ∃ n : ℕ+, (n : ℕ) ≤ N ∧ (c n : ℕ) < s ∧ 1 ≤ (n : ℤ) - Ds ∧ z = ((n : ℤ) - Ds).toNat := by
  unfold candidates
  rw [List.mem_filterMap, length_labels]
  constructor
  · rintro ⟨j, hj, hz⟩
    rw [List.mem_range] at hj
    obtain ⟨hcn, hpos, rfl⟩ := candidate_spec hz
    rw [getD_labels c hj] at hcn
    have hcast : ((j.succPNat : ℕ+) : ℤ) = ((j + 1 : ℕ) : ℤ) := by simp
    exact ⟨j.succPNat, by rw [Nat.succPNat_coe]; omega, hcn, by rw [hcast]; exact hpos,
      by rw [hcast]⟩
  · rintro ⟨n, hnN, hcn, hpos, rfl⟩
    have hn := n.pos
    refine ⟨(n : ℕ) - 1, List.mem_range.mpr (by omega), ?_⟩
    have hsucc : ((n : ℕ) - 1).succPNat = n := PNat.eq (by rw [Nat.succPNat_coe]; omega)
    rw [getD_labels c (by omega), hsucc, Nat.sub_add_cancel (show 1 ≤ (n : ℕ) from hn),
      ite_eq_left ⟨hcn, hpos⟩]

/-- `∀ r < t, P (r + 1)` is `∀ r ∈ [1, t], P r`: the checks of Lemma 17's algorithm run over the
times `1, …, t`. -/
theorem forall_mem_range_succ_iff (P : ℕ → Prop) (t : ℕ) :
    (∀ r ∈ List.range t, P (r + 1)) ↔ ∀ r, 1 ≤ r → r ≤ t → P r := by
  constructor
  · intro h r hr1 hrt
    have := h (r - 1) (List.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel hr1] at this
  · intro h r hr
    rw [List.mem_range] at hr
    exact h (r + 1) (by omega) (by omega)

/-- What `stayedOn` checks: `z + D_r ≥ 1` at every time `1 ≤ r ≤ t`. -/
theorem stayedOn_iff (u : List (ℤ × Bool)) (z : ℕ) :
    stayedOn u z = true ↔ ∀ r, 1 ≤ r → r ≤ u.length → 1 ≤ (z : ℤ) + (inputAt u r).1 := by
  rw [stayedOn, decide_eq_true_iff,
    forall_mem_range_succ_iff (fun r => 1 ≤ (z : ℤ) + (inputAt u r).1)]

/-- What `cellsRead` checks: the positions `z + D_r`, `1 ≤ r ≤ t`, read through `toNat`, are at most
the length of the list; for a candidate that stayed on the track, its cells are among those of the
list. -/
theorem cellsRead_iff (u : List (ℤ × Bool)) (ℓ : List ℕ+) (z : ℕ) :
    cellsRead u ℓ z = true ↔
      ∀ r, 1 ≤ r → r ≤ u.length → ((z : ℤ) + (inputAt u r).1).toNat ≤ ℓ.length := by
  rw [cellsRead, decide_eq_true_iff,
    forall_mem_range_succ_iff (fun r => ((z : ℤ) + (inputAt u r).1).toNat ≤ ℓ.length)]

/-- What `reproduces` checks: at every time `1 ≤ r ≤ t`, the report read from the list is `ρ_r`. -/
theorem reproduces_iff (u : List (ℤ × Bool)) (ℓ : List ℕ+) (z : ℕ) :
    reproduces u ℓ z = true ↔
      ∀ r, 1 ≤ r → r ≤ u.length →
        reportAt ℓ ((z : ℤ) + (inputAt u r).1) r = some (inputAt u r).2 := by
  rw [reproduces, decide_eq_true_iff, forall_mem_range_succ_iff
    (fun r => reportAt ℓ ((z : ℤ) + (inputAt u r).1) r = some (inputAt u r).2)]

/-- The labels `1, …, s - 1` "have all appeared" in the labels of the first `N` cells exactly when
every cell with a label below `s` is one of the first `N`. -/
theorem labelsBelowRead_labels_iff (c : Equiv.Perm ℕ+) (N s : ℕ) :
    labelsBelowRead (labels c N) s = true ↔ ∀ n : ℕ+, (c n : ℕ) < s → (n : ℕ) ≤ N := by
  rw [labelsBelowRead, decide_eq_true_iff]
  constructor
  · intro h n hn
    have hpos := (c n).pos
    have hv := h ((c n : ℕ) - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (show 1 ≤ (c n : ℕ) from hpos), List.mem_map] at hv
    obtain ⟨a, ha, hav⟩ := hv
    rw [show a = c n from PNat.eq hav, mem_labels, Equiv.symm_apply_apply] at ha
    exact ha
  · intro h v hv
    rw [List.mem_range] at hv
    refine List.mem_map.mpr ⟨v.succPNat, (mem_labels c N _).mpr (h _ ?_), by simp⟩
    rw [Equiv.apply_symm_apply, Nat.succPNat_coe]
    omega

/-- Every displacement of the input is at most, in absolute value, the sum of their absolute
values. -/
theorem natAbs_inputAt_le (u : List (ℤ × Bool)) (r : ℕ) :
    (inputAt u r).1.natAbs ≤ (u.map fun p => p.1.natAbs).sum := by
  rw [inputAt, List.getD_eq_getElem?_getD]
  rcases h : u[r - 1]? with _ | p
  · simp
  · exact List.le_sum_of_mem (List.mem_map.mpr ⟨p, List.mem_of_getElem? h, rfl⟩)

/-- The third step of the proof of Lemma 17: the algorithm answers, for every permutation. If every
report is "No", it answers without reading a label. Otherwise, with `s` the time of the first "Yes",
it answers once the list holds the labels `1, …, s - 1`, which happens because `c` is a bijection
(every cell with a label below `s` is at most `C`), and the cells of every candidate that stayed on
the track: a candidate `z = n - D_s` with `n ≤ C` reads cells at most `C + 2B`, where `B` bounds the
displacements. -/
theorem guessRule_answers (c : Equiv.Perm ℕ+) (u : List (ℤ × Bool)) :
    ∃ N, (guessRule u (labels c N)).isSome := by
  by_cases hy : firstYes u = u.length
  · exact ⟨0, by simp [guessRule, hy]⟩
  -- the cells with a label below `s` are at most `C`, and the displacements at most `B`
  obtain ⟨s, hs⟩ : ∃ s, s = firstYes u + 1 := ⟨_, rfl⟩
  let C := ((List.range (s - 1)).map fun v => (c.symm v.succPNat : ℕ)).sum
  let B := (u.map fun p => p.1.natAbs).sum
  have hcell : ∀ n : ℕ+, (c n : ℕ) < s → (n : ℕ) ≤ C := by
    intro n hn
    have hpos := (c n).pos
    have hv : (c n : ℕ) - 1 ∈ List.range (s - 1) := List.mem_range.mpr (by omega)
    have hsucc : ((c n : ℕ) - 1).succPNat = c n := PNat.eq (by rw [Nat.succPNat_coe]; omega)
    have hmem := List.mem_map_of_mem (f := fun v => (c.symm v.succPNat : ℕ)) hv
    simp only [hsucc, Equiv.symm_apply_apply] at hmem
    exact List.le_sum_of_mem hmem
  -- so the algorithm answers on the labels of the first `C + 2B` cells
  have hcheck : labelsBelowRead (labels c (C + 2 * B)) s = true ∧
      ∀ z ∈ candidates (labels c (C + 2 * B)) s (inputAt u s).1,
        stayedOn u z = true → cellsRead u (labels c (C + 2 * B)) z = true := by
    refine ⟨(labelsBelowRead_labels_iff c _ s).mpr fun n hn => (hcell n hn).trans (by omega), ?_⟩
    intro z hz _
    obtain ⟨n, -, hcn, hpos, rfl⟩ := (mem_candidates_labels c _ s _ z).mp hz
    rw [cellsRead_iff, length_labels]
    intro r _ _
    have h1 := hcell n hcn
    have h2 := natAbs_inputAt_le u s
    have h3 := natAbs_inputAt_le u r
    omega
  refine ⟨C + 2 * B, ?_⟩
  rw [guessRule, ite_eq_right hy]
  dsimp only
  rw [← hs, ite_eq_left hcheck]
  rfl

/-- The last step of the proof of Lemma 17: when the algorithm answers, its answer is `S_t`. If
every report is "No", it says "infinite", and `S_t` is infinite. Otherwise, with `s` the time of the
first "Yes": a candidate that stayed on the track and reproduced every report, read from the labels,
is in `S_t`; and every start of `S_t` stood at time `s` on a cell with a label below `s`, one of the
cells of the list since all the labels below `s` appeared, so it is a candidate; it stayed on the
track, its cells were read, and it reproduced every report. The candidates that pass form `S_t`,
which is therefore finite, in increasing order. -/
theorem guessRule_sound (c : Equiv.Perm ℕ+) (u : List (ℤ × Bool)) (N : ℕ)
    (v : Option (List ℕ+)) (h : guessRule u (labels c N) = some v) :
    (v = none ↔ (consistentStarts c (fun s => (inputAt u s).1) (fun s => (inputAt u s).2)
        u.length).Infinite) ∧
      ∀ l, v = some l → l.Pairwise (· < ·) ∧
        ∀ z, z ∈ l ↔ z ∈ consistentStarts c (fun s => (inputAt u s).1) (fun s => (inputAt u s).2)
          u.length := by
  unfold guessRule at h
  by_cases hy : firstYes u = u.length
  · -- every report is "No": the algorithm says "infinite", and `S_t` is infinite
    rw [ite_eq_left hy] at h
    obtain rfl := (Option.some.inj h).symm
    exact ⟨iff_of_true rfl (consistentStarts_infinite_of_no_yes c _ _ _
      (report_eq_false_of_firstYes hy)), fun l hl => by cases hl⟩
  rw [ite_eq_right hy] at h
  dsimp only at h
  have hi : firstYes u < u.length := lt_of_le_of_ne (firstYes_le u) hy
  have hyes := report_firstYes hi
  obtain ⟨s, hs⟩ : ∃ s, s = firstYes u + 1 := ⟨_, rfl⟩
  rw [← hs] at h hyes
  split_ifs at h with hcheck
  obtain ⟨hlab, hcells⟩ := hcheck
  obtain rfl := (Option.some.inj h).symm
  -- the candidates that stayed on the track and reproduced every report are the starts of `S_t`
  have hmem : ∀ z : ℕ+, z ∈ ((candidates (labels c N) s (inputAt u s).1).filter
      fun z => stayedOn u z && reproduces u (labels c N) z).map Nat.toPNat' ↔
      z ∈ consistentStarts c (fun s => (inputAt u s).1) (fun s => (inputAt u s).2) u.length := by
    intro z
    rw [List.mem_map]
    constructor
    · -- a candidate that passed is in `S_t`
      rintro ⟨y, hy', rfl⟩
      rw [List.mem_filter, Bool.and_eq_true] at hy'
      obtain ⟨hyc, hon, hrep⟩ := hy'
      have hy1 := one_le_of_mem_candidates hyc
      have hcoe : (((y.toPNat' : ℕ+) : ℕ) : ℤ) = (y : ℤ) := by rw [PNat.toPNat'_coe hy1]
      intro r hr1 hrt
      have hon' := (stayedOn_iff u y).mp hon r hr1 hrt
      have hrep' := (reproduces_iff u _ y).mp hrep r hr1 hrt
      rw [reportAt_labels] at hrep'
      split_ifs at hrep' with hle
      refine ⟨by rw [hcoe]; exact hon', ?_⟩
      rw [hcoe]
      exact Option.some.inj hrep'
    · -- a start of `S_t` is a candidate that passes
      intro hz
      obtain ⟨n, hn, hcn⟩ := consistentStarts_subset_candidates (by omega) (by omega) hyes hz
      have hnN := (labelsBelowRead_labels_iff c N s).mp hlab n hcn
      have hzc : (z : ℕ) ∈ candidates (labels c N) s (inputAt u s).1 :=
        (mem_candidates_labels c N s _ z).mpr ⟨n, hnN, hcn, by have := z.pos; omega, by omega⟩
      have hon : stayedOn u z = true :=
        (stayedOn_iff u z).mpr fun r hr1 hrt => (hz r hr1 hrt).1
      have hread := (cellsRead_iff u _ z).mp (hcells z hzc hon)
      refine ⟨z, List.mem_filter.mpr ⟨hzc, ?_⟩, PNat.coe_toPNat' z⟩
      rw [hon, Bool.true_and, reproduces_iff]
      intro r hr1 hrt
      have hzr := hz r hr1 hrt
      have hcell := hread r hr1 hrt
      rw [length_labels] at hcell
      rw [reportAt_labels, ite_eq_left (by omega), hzr.2]
  -- so the answer lists `S_t`, in increasing order, and `S_t` is finite
  have hfin : (consistentStarts c (fun s => (inputAt u s).1) (fun s => (inputAt u s).2)
      u.length).Finite :=
    (List.finite_toSet _).subset fun z hz => (hmem z).mpr hz
  refine ⟨⟨fun h => (by cases h), fun hinf => absurd hfin hinf⟩, fun l hl => ?_⟩
  obtain rfl := Option.some.inj hl
  refine ⟨?_, hmem⟩
  refine List.pairwise_map.mpr (((candidates_sorted _ s _).filter _).imp_of_mem ?_)
  intro a b ha hb hab
  have ha1 := one_le_of_mem_candidates (List.mem_filter.mp ha).1
  have hb1 := one_le_of_mem_candidates (List.mem_filter.mp hb).1
  rw [← PNat.coe_lt_coe, PNat.toPNat'_coe ha1, PNat.toPNat'_coe hb1]
  exact hab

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

Proof, as in the paper. The algorithm is `guessRule`, computable (`primrec_guessRule`). If every
report is "No", `S_t` is infinite (`consistentStarts_infinite_of_no_yes`): a start leaves only by a
"Yes" on one of the `s - 1` cells with a label below `s`, or by falling off the cliff; and the
algorithm says so without reading a label. Otherwise, with `s` the time of the first "Yes", every
start of `S_t` stood at time `s` on a cell with a label below `s`
(`consistentStarts_subset_candidates`); the algorithm asks for longer lists until the labels
`1, …, s - 1` have all appeared, which happens because `c` is a bijection, and until it can read the
cells of every candidate that stayed on the track (`guessRule_answers`); the candidates that pass
form `S_t`, which is therefore finite, and come in increasing order (`guessRule_sound`). Its answer,
its value on the shortest list on which it answers (`answer_eq_of_isSome`), is therefore `S_t`, and
it is `[z]` exactly when `S_t = {z}`.
-/
theorem the_guess_can_be_computed :
    ∃ R : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+)), Computable₂ R ∧
      ∀ (c : Equiv.Perm ℕ+) (u : List (ℤ × Bool)),
        let S := consistentStartsOfHistory c (fun s => u.unzip.1.getD (s - 1) 0) u.unzip.2
        ∃ v, answer R c u = some v ∧ (v = none ↔ S.Infinite) ∧
          (∀ l, v = some l → l.Pairwise (· < ·) ∧ ∀ z, z ∈ l ↔ z ∈ S) ∧
          ∀ z, S = {z} ↔ v = some [z] := by
  refine ⟨guessRule, primrec_guessRule.to_comp, fun c u => ?_⟩
  dsimp only
  rw [consistentStartsOfHistory_unzip c u]
  -- the algorithm answers, and its answer is its value on the shortest list on which it answers
  obtain ⟨N, hN, hs, -⟩ := answer_eq_of_isSome (guessRule_answers c u)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hinf, hlist⟩ := guessRule_sound c u N v hv
  refine ⟨v, hN.trans hv, hinf, hlist, fun z => ?_⟩
  -- the answer is `[z]` exactly when `S_t = {z}`
  rcases v with _ | l
  · have hS := hinf.mp rfl
    exact ⟨fun h => (hS (by rw [h]; exact Set.finite_singleton z)).elim, fun h => by cases h⟩
  · obtain ⟨hsorted, hmem⟩ := hlist l rfl
    constructor
    · intro hS
      have hl : ∀ w, w ∈ l ↔ w = z := fun w => by rw [hmem, hS, Set.mem_singleton_iff]
      rcases l with _ | ⟨a, rest⟩
      · exact absurd ((hl z).mpr rfl) List.not_mem_nil
      · have ha : a = z := (hl a).mp List.mem_cons_self
        rcases rest with _ | ⟨b, rest'⟩
        · rw [ha]
        · have hb : b = z := (hl b).mp (List.mem_cons_of_mem a List.mem_cons_self)
          have hab := List.rel_of_pairwise_cons hsorted List.mem_cons_self
          rw [ha, hb] at hab
          exact absurd hab (lt_irrefl z)
    · intro h
      have hl := Option.some.inj h
      ext w
      rw [← hmem, hl, List.mem_singleton, Set.mem_singleton_iff]

/-- Lemma 17's statement as a property of an algorithm `R`, so that Proposition 19 and Theorem 20
use the lemma through its statement: for every permutation `c` and input `u`, the answer of `R` is
`none` exactly when `S_t` is infinite, and otherwise lists the elements of `S_t` in increasing
order, `[z]` exactly when `S_t = {z}`. -/
def IsGuessAlgorithm (R : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+))) : Prop :=
  ∀ (c : Equiv.Perm ℕ+) (u : List (ℤ × Bool)),
    let S := consistentStartsOfHistory c (fun s => u.unzip.1.getD (s - 1) 0) u.unzip.2
    ∃ v, answer R c u = some v ∧ (v = none ↔ S.Infinite) ∧
      (∀ l, v = some l → l.Pairwise (· < ·) ∧ ∀ z, z ∈ l ↔ z ∈ S) ∧
      ∀ z, S = {z} ↔ v = some [z]

/-- Lemma 17 gives an algorithm with the property `IsGuessAlgorithm`, since the property copies its
statement. So what Proposition 19 and Theorem 20 prove about every algorithm with this property
holds for one that Lemma 17 provides. -/
theorem exists_isGuessAlgorithm :
    ∃ R : List (ℤ × Bool) → List ℕ+ → Option (Option (List ℕ+)), Computable₂ R ∧
      IsGuessAlgorithm R :=
  the_guess_can_be_computed

end TrolleyRetrieval
