/-
Copyright 2026 Qin Zhao (Drag0ndddd1118).
Released under the Apache License, Version 2.0 (see LICENSE).

Erdős Problem #293 (JSP-000249) — Base Definitions, Curtiss–Sylvester Doubly Exponential Upper Bound,
van Doorn–Tang Monotonicity Lemma 2.1, and Pronic Small-Marker Representations (100% Pure Mathlib).
-/
import Mathlib

open scoped BigOperators

namespace Erdos293

private lemma finset_one_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi => by have := h i hi; omega)

/-! ### Verbatim `FormalConjectures/ErdosProblems/293.lean` definitions -/

/-- Ordered, positive, distinct denominators, exactly `k` terms, with reciprocal sum `1`. -/
def Decomposition (k : ℕ) (ns : List ℕ) : Prop :=
  ns.length = k ∧
  (∀ n ∈ ns, 1 ≤ n) ∧
  ns.Pairwise (fun a b => a < b) ∧
  (ns.map (fun (n : ℕ) => (1 : ℚ) / (n : ℚ))).sum = 1

/-- The denominator `m` occurs in a `k`-term decomposition. The tuple may depend on `m`. -/
def Occurs (k m : ℕ) : Prop :=
  ∃ ns : List ℕ, Decomposition k ns ∧ m ∈ ns

/-- Relational specification of `m = v(k)`, with the essential restriction `m > 1`.
This does not assert existence for arbitrary `k`. -/
def IsFirstMissing (k m : ℕ) : Prop :=
  1 < m ∧ ¬ Occurs k m ∧
  ∀ j : ℕ, 1 < j → j < m → Occurs k j

/-- Statement of van Doorn–Tang, Theorem 1.1: `v(k) ≥ exp(c * k^2)` for a uniform `c > 0`. -/
def VanDoornTangLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ m : ℕ, IsFirstMissing k m ∧
      Real.exp (c * (k : ℝ) ^ 2) ≤ (m : ℝ)

/-- Eventual double-exponential lower bound: `v(k) ≥ exp(exp(c * k))` for all `k ≥ K`. -/
def DoubleExponentialLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, 1 ≤ K ∧
    ∀ k : ℕ, K ≤ k → ∃ m : ℕ, IsFirstMissing k m ∧
      Real.exp (Real.exp (c * (k : ℝ))) ≤ (m : ℝ)

/-- Classical Curtiss–Sylvester doubly exponential upper bound on `v(k)`. -/
def SylvesterUpperBound : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ m : ℕ, IsFirstMissing k m ∧
      m ≤ 1 + k ^ (2 ^ (k - 1))

/-- Full matching double-exponential growth order of `v(k)`. -/
def DoubleExponentialOrder : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ K : ℕ, 1 ≤ K ∧
    ∀ k : ℕ, K ≤ k → ∃ m : ℕ, IsFirstMissing k m ∧
      Real.exp (Real.exp (c₁ * (k : ℝ))) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ Real.exp (Real.exp (c₂ * (k : ℝ)))

/-- Uniqueness of the relationally specified minimum. -/
theorem firstMissing_unique {k a b : ℕ}
    (ha : IsFirstMissing k a) (hb : IsFirstMissing k b) : a = b := by
  rcases ha with ⟨ha1, haNot, haBefore⟩
  rcases hb with ⟨hb1, hbNot, hbBefore⟩
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim (haNot (hbBefore a ha1 hab))
  · exact hab
  · exact False.elim (hbNot (haBefore b hb1 hab))

/-! ### Helper conversions between `List ℕ` and `Finset ℕ` -/

private lemma sum_map_sort_eq_sum (S : Finset ℕ) (f : ℕ → ℚ) :
    ((S.sort (· ≤ ·)).map f).sum = ∑ x ∈ S, f x := by
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext x
  simp

/-- Sorting a finite set of positive integers with reciprocal sum `1` yields a `Decomposition`. -/
lemma decomposition_of_finset {S : Finset ℕ}
    (hpos : ∀ x ∈ S, 1 ≤ x)
    (hsum : ∑ x ∈ S, (1 : ℚ) / (x : ℚ) = 1) :
    Decomposition S.card (S.sort (· ≤ ·)) := by
  refine ⟨S.length_sort (· ≤ ·), ?_, ?_, ?_⟩
  · intro n hn
    exact hpos n ((S.mem_sort (· ≤ ·)).mp hn)
  · have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp (fun {a b} ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2)
  · rw [sum_map_sort_eq_sum]
    exact hsum

lemma occurs_of_finset {S : Finset ℕ} {m : ℕ}
    (hpos : ∀ x ∈ S, 1 ≤ x)
    (hsum : ∑ x ∈ S, (1 : ℚ) / (x : ℚ) = 1)
    (hm : m ∈ S) :
    Occurs S.card m :=
  ⟨S.sort (· ≤ ·), decomposition_of_finset hpos hsum, (S.mem_sort (· ≤ ·)).mpr hm⟩

private lemma decomposition_to_finset {k : ℕ} {ns : List ℕ} (h : Decomposition k ns) :
    ns.toFinset.card = k ∧
    (∀ x ∈ ns.toFinset, 1 ≤ x) ∧
    (∑ x ∈ ns.toFinset, (1 : ℚ) / (x : ℚ) = 1) ∧
    (∀ m, m ∈ ns → m ∈ ns.toFinset) := by
  rcases h with ⟨hlen, hpos, hpw, hsum⟩
  have hnd : ns.Nodup := hpw.imp (fun {a b} hab => ne_of_lt hab)
  refine ⟨?_, ?_, ?_, fun m hm => List.mem_toFinset.mpr hm⟩
  · rw [List.toFinset_card_of_nodup hnd, hlen]
  · intro x hx
    exact hpos x (List.mem_toFinset.mp hx)
  · rw [← List.sum_toFinset (fun (n : ℕ) => (1 : ℚ) / (n : ℚ)) hnd] at hsum
    exact hsum

private lemma list_get_strictMono {ns : List ℕ} (hpw : ns.Pairwise (· < ·)) :
    StrictMono (fun i : Fin ns.length => ns.get i) := by
  intro i j hij
  exact (List.pairwise_iff_get.mp hpw) i j hij

/-! ### Part 1: Curtiss–Sylvester Doubly Exponential Upper Bound -/

private lemma sum_two_pow_range (n : ℕ) :
    ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega

/-- Curtiss–Sylvester bound (Lemma 9 of Bloom–van Doorn 2026):
in any `k`-term decomposition `n₀ < n₁ < ⋯ < n_{k-1}` of `1`, `n_i ≤ k ^ (2 ^ i)`. -/
lemma decomposition_get_le {k : ℕ} {ns : List ℕ} (hdec : Decomposition k ns) :
    ∀ i : Fin ns.length, ns.get i ≤ k ^ (2 ^ i.val) := by
  rcases hdec with ⟨hlen, hpos, hpw, hsum⟩
  have hmono : StrictMono (fun i : Fin ns.length => ns.get i) := list_get_strictMono hpw
  have hfpos : ∀ i : Fin ns.length, 1 ≤ ns.get i := fun i => hpos _ (List.get_mem ns i)
  have hsum_fin : (∑ i : Fin ns.length, (1 : ℚ) / (ns.get i : ℚ)) = 1 := by
    have : ns.map (fun (n : ℕ) => (1 : ℚ) / (n : ℚ)) =
        List.ofFn (fun i : Fin ns.length => (1 : ℚ) / (ns.get i : ℚ)) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [this, List.sum_ofFn] at hsum
    exact hsum
  -- Strong induction on i.val
  intro i
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    let pref : Finset (Fin ns.length) := Finset.univ.filter (fun j => j.val < m)
    let tail : Finset (Fin ns.length) := Finset.univ.filter (fun j => m ≤ j.val)
    let P : ℕ := ∏ j ∈ pref, ns.get j
    have hP_pos : 1 ≤ P :=
      finset_one_le_prod pref _ (fun j _ => hfpos j)
    have hsplit : (∑ j ∈ pref, (1 : ℚ) / (ns.get j : ℚ)) +
        (∑ j ∈ tail, (1 : ℚ) / (ns.get j : ℚ)) = 1 := by
      have hd : Disjoint pref tail := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [pref, tail, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
        omega
      have hu : pref ∪ tail = Finset.univ := by
        ext j
        simp only [pref, tail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        omega
      rw [← Finset.sum_union hd, hu, hsum_fin]
    -- P * sum_{j ∈ pref} 1/f_j is a natural number ≤ P
    let Qnat : ℕ := ∑ j ∈ pref, P / ns.get j
    have hPQ : (P : ℚ) * (∑ j ∈ pref, (1 : ℚ) / (ns.get j : ℚ)) = (Qnat : ℚ) := by
      rw [Finset.mul_sum]
      simp only [Qnat, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hdvd : ns.get j ∣ P := Finset.dvd_prod_of_mem _ hj
      have hjpos : (ns.get j : ℚ) ≠ 0 := by
        have := hfpos j; positivity
      rw [Nat.cast_div hdvd hjpos]
      ring
    -- Tail sum is strictly positive since i ∈ tail
    have htail_pos : (0 : ℚ) < ∑ j ∈ tail, (1 : ℚ) / (ns.get j : ℚ) := by
      apply Finset.sum_pos
      · intro j _
        have := hfpos j; positivity
      · exact ⟨i, by simp [tail, hn]⟩
    have hQltP : Qnat < P := by
      have h1 : (Qnat : ℚ) < (P : ℚ) := by
        have hPmul : (P : ℚ) * (∑ j ∈ pref, (1 : ℚ) / (ns.get j : ℚ)) +
            (P : ℚ) * (∑ j ∈ tail, (1 : ℚ) / (ns.get j : ℚ)) = (P : ℚ) := by
          rw [← mul_add, hsplit, mul_one]
        have hposP : (0 : ℚ) < (P : ℚ) := by positivity
        have hpt : (0 : ℚ) < (P : ℚ) * (∑ j ∈ tail, (1 : ℚ) / (ns.get j : ℚ)) :=
          mul_pos hposP htail_pos
        linarith
      exact_mod_cast h1
    have htail_ge : (1 : ℚ) / (P : ℚ) ≤ ∑ j ∈ tail, (1 : ℚ) / (ns.get j : ℚ) := by
      have h1 : (1 : ℚ) ≤ (P : ℚ) - (Qnat : ℚ) := by
        have : Qnat + 1 ≤ P := hQltP
        have : (Qnat : ℚ) + 1 ≤ (P : ℚ) := by exact_mod_cast this
        linarith
      have hPmul : (P : ℚ) * (∑ j ∈ tail, (1 : ℚ) / (ns.get j : ℚ)) = (P : ℚ) - (Qnat : ℚ) := by
        have : (P : ℚ) * (∑ j ∈ pref, (1 : ℚ) / (ns.get j : ℚ)) +
            (P : ℚ) * (∑ j ∈ tail, (1 : ℚ) / (ns.get j : ℚ)) = (P : ℚ) := by
          rw [← mul_add, hsplit, mul_one]
        linarith
      have hPposQ : (0 : ℚ) < (P : ℚ) := by positivity
      rw [div_le_iff₀ hPposQ]
      linarith
    -- Tail sum is at most k / ns.get i
    have htail_le : ∑ j ∈ tail, (1 : ℚ) / (ns.get j : ℚ) ≤ (k : ℚ) / (ns.get i : ℚ) := by
      calc
        ∑ j ∈ tail, (1 : ℚ) / (ns.get j : ℚ)
            ≤ ∑ _j ∈ tail, (1 : ℚ) / (ns.get i : ℚ) := by
              apply Finset.sum_le_sum
              intro j hj
              simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hij : i ≤ j := by exact Fin.le_iff_val_le_val.mpr (by omega)
              have hfij : (ns.get i : ℚ) ≤ (ns.get j : ℚ) := by
                exact_mod_cast hmono.monotone hij
              have hipos : (0 : ℚ) < (ns.get i : ℚ) := by
                have := hfpos i; positivity
              exact div_le_div_of_nonneg_left (by norm_num) hipos hfij
        _ = (tail.card : ℚ) / (ns.get i : ℚ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (k : ℚ) / (ns.get i : ℚ) := by
              have hcard : tail.card ≤ k := by
                calc tail.card ≤ (Finset.univ : Finset (Fin ns.length)).card :=
                      Finset.card_le_univ tail
                  _ = ns.length := Fintype.card_fin ns.length
                  _ = k := hlen
              have hipos : (0 : ℚ) < (ns.get i : ℚ) := by
                have := hfpos i; positivity
              exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hipos.le
    -- Combine to get ns.get i ≤ k * P
    have hstep : ns.get i ≤ k * P := by
      have h1 : (1 : ℚ) / (P : ℚ) ≤ (k : ℚ) / (ns.get i : ℚ) := htail_ge.trans htail_le
      have hPposQ : (0 : ℚ) < (P : ℚ) := by positivity
      have hipos : (0 : ℚ) < (ns.get i : ℚ) := by
        have := hfpos i; positivity
      rw [div_le_div_iff₀ hPposQ hipos] at h1
      have : (ns.get i : ℚ) ≤ (k * P : ℕ) := by push_cast; linarith
      exact_mod_cast this
    -- Bound P by k ^ (2 ^ m - 1) using IH
    have hP_le : P ≤ k ^ (2 ^ m - 1) := by
      calc
        P = ∏ j ∈ pref, ns.get j := rfl
        _ ≤ ∏ j ∈ pref, k ^ (2 ^ j.val) := by
              gcongr with j hj
              simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ih j.val hj j rfl
        _ = k ^ (∑ j ∈ pref, 2 ^ j.val) := by rw [Finset.prod_pow_eq_pow_sum]
        _ = k ^ (∑ r ∈ Finset.range m, 2 ^ r) := by
              congr 1
              apply Finset.sum_bij (fun j _ => j.val)
              · intro j hj
                simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact Finset.mem_range.mpr hj
              · intro j₁ _ j₂ _ h; exact Fin.ext h
              · intro r hr
                have hr' : r < m := Finset.mem_range.mp hr
                refine ⟨⟨r, by omega⟩, ?_, rfl⟩
                simp [pref, hr']
              · intro j _; rfl
        _ = k ^ (2 ^ m - 1) := by rw [sum_two_pow_range]
    calc
      ns.get i ≤ k * P := hstep
      _ ≤ k * k ^ (2 ^ m - 1) := Nat.mul_le_mul_left k hP_le
      _ = k ^ (2 ^ m - 1 + 1) := by rw [← pow_succ']
      _ = k ^ (2 ^ m) := by
            congr 1
            have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
            omega

/-- Every denominator occurring in a `k`-term decomposition (`k ≥ 1`) is at most `k ^ (2 ^ (k - 1))`. -/
theorem occurs_le_pow {k m : ℕ} (hk : 1 ≤ k) (h : Occurs k m) :
    m ≤ k ^ (2 ^ (k - 1)) := by
  obtain ⟨ns, hdec, hm⟩ := h
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
  have h1 := decomposition_get_le hdec i
  have h2 : i.val ≤ k - 1 := by
    have := i.isLt
    have hlen : ns.length = k := hdec.1
    omega
  exact h1.trans (Nat.pow_le_pow_right hk (Nat.pow_le_pow_right (by decide) h2))

theorem not_occurs_succ_pow {k : ℕ} (hk : 1 ≤ k) :
    ¬ Occurs k (1 + k ^ (2 ^ (k - 1))) := by
  intro h
  have := occurs_le_pow hk h
  omega

/-- The least integer `m > 1` not occurring in any `k`-term decomposition of `1` (`0` for `k = 0`). -/
noncomputable def v (k : ℕ) : ℕ :=
  if hk : 1 ≤ k then
    @Nat.find (fun m => 1 < m ∧ ¬ Occurs k m) (Classical.decPred _)
      ⟨1 + k ^ (2 ^ (k - 1)),
       by have := Nat.one_le_pow (2 ^ (k - 1)) k hk; omega,
       not_occurs_succ_pow hk⟩
  else 0

theorem v_isFirstMissing {k : ℕ} (hk : 1 ≤ k) : IsFirstMissing k (v k) := by
  classical
  have hex : ∃ m : ℕ, 1 < m ∧ ¬ Occurs k m :=
    ⟨1 + k ^ (2 ^ (k - 1)),
     by have := Nat.one_le_pow (2 ^ (k - 1)) k hk; omega,
     not_occurs_succ_pow hk⟩
  have hspec := @Nat.find_spec (fun m => 1 < m ∧ ¬ Occurs k m) (Classical.decPred _) hex
  have hmin := fun j (hj1 : 1 < j) (hj2 : j < v k) =>
    @Nat.find_min (fun m => 1 < m ∧ ¬ Occurs k m) (Classical.decPred _) hex j
      (by simpa [v, hk] using hj2)
  refine ⟨by simpa [v, hk] using hspec.1, by simpa [v, hk] using hspec.2, ?_⟩
  intro j hj1 hj2
  have hn := hmin j hj1 hj2
  push Not at hn
  exact hn hj1

theorem v_le_sylvester {k : ℕ} (hk : 1 ≤ k) : v k ≤ 1 + k ^ (2 ^ (k - 1)) := by
  classical
  have hex : ∃ m : ℕ, 1 < m ∧ ¬ Occurs k m :=
    ⟨1 + k ^ (2 ^ (k - 1)),
     by have := Nat.one_le_pow (2 ^ (k - 1)) k hk; omega,
     not_occurs_succ_pow hk⟩
  have hle := @Nat.find_min' (fun m => 1 < m ∧ ¬ Occurs k m) (Classical.decPred _) hex
    (1 + k ^ (2 ^ (k - 1)))
    ⟨by have := Nat.one_le_pow (2 ^ (k - 1)) k hk; omega, not_occurs_succ_pow hk⟩
  simpa [v, hk] using hle

/-- Classical Curtiss–Sylvester upper bound: for all `k ≥ 1`, `v(k) ≤ 1 + k ^ (2 ^ (k - 1))`. -/
theorem sylvesterUpperBound : SylvesterUpperBound :=
  fun k hk => ⟨v k, v_isFirstMissing hk, v_le_sylvester hk⟩

/-! ### Part 2: Small-length facts and van Doorn–Tang Monotonicity Lemma 2.1 -/

private lemma decomposition_ge_two {k : ℕ} {ns : List ℕ} (hk : 2 ≤ k) (hdec : Decomposition k ns) :
    ∀ n ∈ ns, 2 ≤ n := by
  rcases hdec with ⟨hlen, hpos, hpw, hsum⟩
  intro n hn
  have hn1 : 1 ≤ n := hpos n hn
  by_contra hlt
  have hneq1 : n = 1 := by omega
  subst hneq1
  have hnd : ns.Nodup := hpw.imp (fun {a b} hab => ne_of_lt hab)
  have hsumS : ∑ x ∈ ns.toFinset, (1 : ℚ) / (x : ℚ) = 1 := by
    rw [← List.sum_toFinset _ hnd] at hsum; exact hsum
  have h1mem : 1 ∈ ns.toFinset := List.mem_toFinset.mpr hn
  have hcard : 2 ≤ ns.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, hlen]; exact hk
  have herase_ne : (ns.toFinset.erase 1).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem h1mem]
    omega
  have hpos_rest : (0 : ℚ) < ∑ x ∈ ns.toFinset.erase 1, (1 : ℚ) / (x : ℚ) := by
    apply Finset.sum_pos
    · intro x hx
      have hx1 : 1 ≤ x := hpos x (List.mem_toFinset.mp (Finset.mem_of_mem_erase hx))
      positivity
    · exact herase_ne
  have hsplit := Finset.add_sum_erase ns.toFinset (fun x => (1 : ℚ) / (x : ℚ)) h1mem
  simp only [Nat.cast_one, div_one] at hsplit
  linarith

lemma decomposition_length_ge_three {k : ℕ} {ns : List ℕ}
    (hk : 2 ≤ k) (hdec : Decomposition k ns) : 3 ≤ k := by
  by_contra hlt
  have hk2 : k = 2 := by omega
  have hge2 := decomposition_ge_two hk hdec
  rcases hdec with ⟨hlen, _, hpw, hsum⟩
  cases ns with
  | nil => simp [hk2] at hlen
  | cons a rest =>
    cases rest with
    | nil => simp [hk2] at hlen
    | cons b rest2 =>
      cases rest2 with
      | cons c rest3 => simp [hk2] at hlen
      | nil =>
        simp only [List.pairwise_cons, List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, List.Pairwise.nil, and_true] at hpw
        have ha2 : 2 ≤ a := hge2 a (by simp)
        have hb3 : 3 ≤ b := by
          have := hge2 b (by simp)
          have hlt_ab : a < b := hpw b rfl
          omega
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
        have h1 : (1 : ℚ) / (a : ℚ) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast ha2)
        have h2 : (1 : ℚ) / (b : ℚ) ≤ 1 / 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hb3)
        linarith

lemma v_one_eq_two : v 1 = 2 := by
  have h := v_isFirstMissing (k := 1) (by decide)
  have hle := v_le_sylvester (k := 1) (by decide)
  have hgt := h.1
  norm_num at hle
  omega

lemma v_two_eq_two : v 2 = 2 := by
  have h := v_isFirstMissing (k := 2) (by decide)
  have h2 : ¬ Occurs 2 2 := by
    rintro ⟨ns, hdec, _⟩
    have := decomposition_length_ge_three (by decide : 2 ≤ 2) hdec
    omega
  exact firstMissing_unique h ⟨by decide, h2, fun j hj1 hj2 => by omega⟩

private lemma split_unit_basic {b : ℕ} (hb : 1 ≤ b) :
    (1 : ℚ) / ((b + 1 : ℕ) : ℚ) + (1 : ℚ) / ((b * (b + 1) : ℕ) : ℚ) = (1 : ℚ) / (b : ℚ) := by
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hb1 : (b : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

private lemma split_unit_factor {s a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : s = a * b) :
    (1 : ℚ) / ((s + a : ℕ) : ℚ) + (1 : ℚ) / ((b * (s + a) : ℕ) : ℚ) = (1 : ℚ) / (s : ℚ) := by
  have ha0 : (a : ℚ) ≠ 0 := by positivity
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hs0 : (s : ℚ) ≠ 0 := by subst hab; positivity
  have hsa0 : (s + a : ℚ) ≠ 0 := by positivity
  have habQ : (s : ℚ) = (a : ℚ) * (b : ℚ) := by exact_mod_cast hab
  push_cast
  rw [habQ]
  field_simp

/-- Replacing one element `x ∈ S` by two distinct positive integers `y₁, y₂ ∉ S.erase x`
whose reciprocals sum to `1/x` yields a decomposition of size `S.card + 1`. -/
private lemma occurs_replace_pair {S : Finset ℕ} {m x y₁ y₂ : ℕ}
    (hpos : ∀ z ∈ S, 1 ≤ z)
    (hsum : ∑ z ∈ S, (1 : ℚ) / (z : ℚ) = 1)
    (hx : x ∈ S)
    (hy₁_pos : 1 ≤ y₁) (hy₂_pos : 1 ≤ y₂) (hne : y₁ ≠ y₂)
    (hy₁_not : y₁ ∉ S.erase x) (hy₂_not : y₂ ∉ S.erase x)
    (hsplit : (1 : ℚ) / (y₁ : ℚ) + (1 : ℚ) / (y₂ : ℚ) = (1 : ℚ) / (x : ℚ))
    (hm : m ∈ S.erase x) :
    Occurs (S.card + 1) m := by
  let S' : Finset ℕ := insert y₁ (insert y₂ (S.erase x))
  have hcard : S'.card = S.card + 1 := by
    have h1 : y₁ ∉ insert y₂ (S.erase x) := by
      simp [hne, hy₁_not]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hy₂_not,
      Finset.card_erase_of_mem hx]
    have hxcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  have hpos' : ∀ z ∈ S', 1 ≤ z := by
    intro z hz
    simp only [S', Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact hy₁_pos
    · exact hy₂_pos
    · exact hpos z (Finset.mem_of_mem_erase hz)
  have hsum' : ∑ z ∈ S', (1 : ℚ) / (z : ℚ) = 1 := by
    have h1 : y₁ ∉ insert y₂ (S.erase x) := by simp [hne, hy₁_not]
    rw [Finset.sum_insert h1, Finset.sum_insert hy₂_not]
    have hbase := Finset.add_sum_erase S (fun z => (1 : ℚ) / (z : ℚ)) hx
    linarith
  have hm' : m ∈ S' := by
    simp [S', hm]
  rw [← hcard]
  exact occurs_of_finset hpos' hsum' hm'

/-- **van Doorn–Tang Lemma 2.1** (`arXiv:2512.22083v2`):
For all `k ≥ 2`, every denominator occurring in a `k`-term decomposition of `1`
also occurs in a `(k + 1)`-term decomposition of `1`. -/
theorem occurs_mono {k m : ℕ} (hk : 2 ≤ k) (h : Occurs k m) : Occurs (k + 1) m := by
  obtain ⟨ns, hdec, hm_ns⟩ := h
  have hk3 : 3 ≤ k := decomposition_length_ge_three hk hdec
  have hge2 : ∀ x ∈ ns, 2 ≤ x := decomposition_ge_two hk hdec
  obtain ⟨hcard, hpos, hsum, hmemS⟩ := decomposition_to_finset hdec
  rcases hdec with ⟨hlen, _, hpw, _⟩
  have hmono : StrictMono (fun i : Fin ns.length => ns.get i) := list_get_strictMono hpw
  let iLast : Fin ns.length := ⟨k - 1, by omega⟩
  let iPrev : Fin ns.length := ⟨k - 2, by omega⟩
  let last : ℕ := ns.get iLast
  let s : ℕ := ns.get iPrev
  have hlast_mem : last ∈ ns.toFinset := hmemS last (List.get_mem ns iLast)
  have hs_mem : s ∈ ns.toFinset := hmemS s (List.get_mem ns iPrev)
  have hs_lt_last : s < last := hmono (by exact Fin.mk_lt_mk.mpr (by omega))
  have hle_last : ∀ x ∈ ns.toFinset, x ≤ last := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    have hjlt := j.isLt
    exact hmono.monotone (Fin.le_iff_val_le_val.mpr (by dsimp [iLast]; omega))
  have hle_s : ∀ x ∈ ns.toFinset, x ≠ last → x ≤ s := by
    intro x hx hne
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    have hjlt := j.isLt
    have hjl : j.val ≠ k - 1 := by
      intro heq
      apply hne
      congr 1
      exact Fin.ext heq
    exact hmono.monotone (Fin.le_iff_val_le_val.mpr (by dsimp [iPrev]; omega))
  have hlt_s : ∀ x ∈ ns.toFinset, x ≠ last → x ≠ s → x < s := by
    intro x hx hne1 hne2
    exact lt_of_le_of_ne (hle_s x hx hne1) hne2
  have hs_ge3 : 3 ≤ s := by
    let i0 : Fin ns.length := ⟨0, by omega⟩
    have h02 : 2 ≤ ns.get i0 := hge2 _ (List.get_mem ns i0)
    have h0s : ns.get i0 < s := hmono (Fin.mk_lt_mk.mpr (by omega))
    omega
  have hlast_ge2 : 2 ≤ last := by omega
  -- Case 1: m ≠ last -> split last into {last + 1, last * (last + 1)}
  by_cases hm_eq : m = last
  · subst hm_eq
    -- Case 2: last ∉ {s + 1, s * (s + 1)} -> split s into {s + 1, s * (s + 1)}
    by_cases hbad : last = s + 1 ∨ last = s * (s + 1)
    · -- Cases 3 & 4: last ∈ {s + 1, s * (s + 1)}
      by_cases hs_prime : s.Prime
      · -- Case 4: s is an odd prime -> impossible mod s!
        exfalso
        let R : Finset ℕ := (ns.toFinset.erase last).erase s
        have hlast_not_R : last ∉ R := by simp [R]
        have hs_not_R : s ∉ R := by simp [R]
        have hs_in_er : s ∈ ns.toFinset.erase last :=
          Finset.mem_erase.mpr ⟨ne_of_lt hs_lt_last, hs_mem⟩
        have hsum_split : (∑ u ∈ R, (1 : ℚ) / (u : ℚ)) +
            (1 : ℚ) / (s : ℚ) + (1 : ℚ) / (last : ℚ) = 1 := by
          have h1 := Finset.add_sum_erase ns.toFinset (fun z => (1 : ℚ) / (z : ℚ)) hlast_mem
          have h2 := Finset.add_sum_erase (ns.toFinset.erase last)
            (fun z => (1 : ℚ) / (z : ℚ)) hs_in_er
          linarith
        let P : ℕ := ∏ u ∈ R, u
        have hP_pos : 1 ≤ P := finset_one_le_prod R _ (fun u hu =>
          hpos u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)))
        have hs_not_dvd_P : ¬ (s ∣ P) := by
          rw [Prime.dvd_finsetProd_iff hs_prime.prime]
          rintro ⟨u, hu, hdvd⟩
          have hu_mem : u ∈ ns.toFinset :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
          have hu_ne_last : u ≠ last := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
          have hu_ne_s : u ≠ s := (Finset.mem_erase.mp hu).1
          have hu_lt : u < s := hlt_s u hu_mem hu_ne_last hu_ne_s
          have hu_pos : 0 < u := hpos u hu_mem
          have := Nat.le_of_dvd hu_pos hdvd
          omega
        -- Clear denominators by multiplying by P * s * (s + 1)
        let Qnat : ℕ := ∑ u ∈ R, P / u
        have hPQ : (P : ℚ) * (∑ u ∈ R, (1 : ℚ) / (u : ℚ)) = (Qnat : ℚ) := by
          rw [Finset.mul_sum]
          simp only [Qnat, Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro u hu
          have hdvd : u ∣ P := Finset.dvd_prod_of_mem _ hu
          have hupos : (u : ℚ) ≠ 0 := by
            have := hpos u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)); positivity
          rw [Nat.cast_div hdvd hupos]
          ring
        have hs0 : (s : ℚ) ≠ 0 := by positivity
        have hs10 : ((s + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        have hP0 : (P : ℚ) ≠ 0 := by positivity
        rcases hbad with hlast_eq | hlast_eq
        · -- last = s + 1: (P - Qnat) * s * (s + 1) = P * (2 * s + 1)
          have heqQ : ((P : ℚ) - (Qnat : ℚ)) * ((s : ℚ) * (s + 1 : ℚ)) =
              (P : ℚ) * (2 * (s : ℚ) + 1) := by
            have hmul : (P : ℚ) * (s : ℚ) * (s + 1 : ℚ) *
                ((∑ u ∈ R, (1 : ℚ) / (u : ℚ)) + 1 / (s : ℚ) + 1 / (last : ℚ)) =
                (P : ℚ) * (s : ℚ) * (s + 1 : ℚ) := by
              rw [hsum_split, mul_one]
            rw [hlast_eq] at hmul
            push_cast at hmul
            have hRmul : (P : ℚ) * (s : ℚ) * (s + 1 : ℚ) * (∑ u ∈ R, (1 : ℚ) / (u : ℚ)) =
                (Qnat : ℚ) * ((s : ℚ) * (s + 1 : ℚ)) := by
              calc _ = ((P : ℚ) * (∑ u ∈ R, (1 : ℚ) / (u : ℚ))) * ((s : ℚ) * (s + 1 : ℚ)) := by
                    ring
                _ = _ := by rw [hPQ]
            have hsmul : (P : ℚ) * (s : ℚ) * (s + 1 : ℚ) * (1 / (s : ℚ)) =
                (P : ℚ) * (s + 1 : ℚ) := by field_simp
            have hs1mul : (P : ℚ) * (s : ℚ) * (s + 1 : ℚ) * (1 / ((s : ℚ) + 1)) =
                (P : ℚ) * (s : ℚ) := by field_simp
            linarith
          have hQleP : Qnat ≤ P := by
            have h : (0 : ℚ) ≤ (P : ℚ) - (Qnat : ℚ) := by
              have hposR : (0 : ℚ) < (P : ℚ) * (2 * (s : ℚ) + 1) := by positivity
              have hposS : (0 : ℚ) < (s : ℚ) * ((s : ℚ) + 1) := by positivity
              nlinarith
            exact_mod_cast (show (Qnat : ℚ) ≤ (P : ℚ) by linarith)
          have heqN : (P - Qnat) * (s * (s + 1)) = P * (2 * s + 1) := by
            have : ((P - Qnat) * (s * (s + 1)) : ℕ) = (P * (2 * s + 1) : ℕ) := by
              exact_mod_cast (by
                rw [Nat.cast_mul, Nat.cast_sub hQleP, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
                convert heqQ using 1; push_cast; ring :
                (((P - Qnat) * (s * (s + 1)) : ℕ) : ℚ) = ((P * (2 * s + 1) : ℕ) : ℚ))
            exact this
          have hdvd_rhs : s ∣ P * (2 * s + 1) := ⟨(P - Qnat) * (s + 1), by linarith⟩
          rcases hs_prime.dvd_mul.mp hdvd_rhs with h1 | h2
          · exact hs_not_dvd_P h1
          · have : s ∣ 1 := by
              have hsub : s ∣ (2 * s + 1) - 2 * s := Nat.dvd_sub h2 (dvd_mul_left s 2)
              simpa using hsub
            have := Nat.le_of_dvd (by decide) this
            omega
        · -- last = s * (s + 1): (P - Qnat) * s * (s + 1) = P * (s + 2)
          have heqQ : ((P : ℚ) - (Qnat : ℚ)) * ((s : ℚ) * (s + 1 : ℚ)) =
              (P : ℚ) * ((s : ℚ) + 2) := by
            have hmul : (P : ℚ) * (s : ℚ) * (s + 1 : ℚ) *
                ((∑ u ∈ R, (1 : ℚ) / (u : ℚ)) + 1 / (s : ℚ) + 1 / (last : ℚ)) =
                (P : ℚ) * (s : ℚ) * (s + 1 : ℚ) := by
              rw [hsum_split, mul_one]
            rw [hlast_eq] at hmul
            push_cast at hmul
            have hRmul : (P : ℚ) * (s : ℚ) * (s + 1 : ℚ) * (∑ u ∈ R, (1 : ℚ) / (u : ℚ)) =
                (Qnat : ℚ) * ((s : ℚ) * (s + 1 : ℚ)) := by
              calc _ = ((P : ℚ) * (∑ u ∈ R, (1 : ℚ) / (u : ℚ))) * ((s : ℚ) * (s + 1 : ℚ)) := by
                    ring
                _ = _ := by rw [hPQ]
            have hsmul : (P : ℚ) * (s : ℚ) * (s + 1 : ℚ) * (1 / (s : ℚ)) =
                (P : ℚ) * (s + 1 : ℚ) := by field_simp
            have hs1mul : (P : ℚ) * (s : ℚ) * (s + 1 : ℚ) * (1 / ((s : ℚ) * ((s : ℚ) + 1))) =
                (P : ℚ) := by field_simp
            linarith
          have hQleP : Qnat ≤ P := by
            have h : (0 : ℚ) ≤ (P : ℚ) - (Qnat : ℚ) := by
              have hposR : (0 : ℚ) < (P : ℚ) * ((s : ℚ) + 2) := by positivity
              have hposS : (0 : ℚ) < (s : ℚ) * ((s : ℚ) + 1) := by positivity
              nlinarith
            exact_mod_cast (show (Qnat : ℚ) ≤ (P : ℚ) by linarith)
          have heqN : (P - Qnat) * (s * (s + 1)) = P * (s + 2) := by
            have : (((P - Qnat) * (s * (s + 1)) : ℕ) : ℚ) = ((P * (s + 2) : ℕ) : ℚ) := by
              rw [Nat.cast_mul, Nat.cast_sub hQleP, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              convert heqQ using 1; push_cast; ring
            exact_mod_cast this
          have hdvd_rhs : s ∣ P * (s + 2) := ⟨(P - Qnat) * (s + 1), by linarith⟩
          rcases hs_prime.dvd_mul.mp hdvd_rhs with h1 | h2
          · exact hs_not_dvd_P h1
          · have : s ∣ 2 := by
              have hsub : s ∣ (s + 2) - s := Nat.dvd_sub h2 (dvd_refl s)
              simpa using hsub
            have := Nat.le_of_dvd (by decide) this
            omega
      · -- Case 3: s is composite -> s = a * b with 2 ≤ a, 2 ≤ b
        rw [Nat.prime_def_lt'] at hs_prime
        push Not at hs_prime
        obtain ⟨a, ha2, ha_lt, ha_dvd⟩ := hs_prime (by omega)
        obtain ⟨b, hab⟩ := ha_dvd
        have hb2 : 2 ≤ b := by nlinarith
        have hb_lt : b < s := by nlinarith
        rw [← hcard]
        refine occurs_replace_pair hpos hsum hs_mem
          (y₁ := s + a) (y₂ := b * (s + a))
          (by omega) (by nlinarith) (by nlinarith) ?_ ?_
          (split_unit_factor (by omega) (by omega) hab)
          (Finset.mem_erase.mpr ⟨ne_of_gt hs_lt_last, hlast_mem⟩)
        · intro hmem
          have hm1 : s + a ∈ ns.toFinset := Finset.mem_of_mem_erase hmem
          have hne_s : s + a ≠ s := (Finset.mem_erase.mp hmem).1
          by_cases hnl : s + a = last
          · rcases hbad with hlast_eq | hlast_eq <;> nlinarith
          · have := hlt_s (s + a) hm1 hnl hne_s; omega
        · intro hmem
          have hm1 : b * (s + a) ∈ ns.toFinset := Finset.mem_of_mem_erase hmem
          have hne_s : b * (s + a) ≠ s := (Finset.mem_erase.mp hmem).1
          by_cases hnl : b * (s + a) = last
          · rcases hbad with hlast_eq | hlast_eq <;> nlinarith
          · have := hlt_s (b * (s + a)) hm1 hnl hne_s; nlinarith
    · -- Case 2: last ∉ {s + 1, s * (s + 1)}
      push Not at hbad
      rw [← hcard]
      refine occurs_replace_pair hpos hsum hs_mem
        (y₁ := s + 1) (y₂ := s * (s + 1))
        (by omega) (by nlinarith) (by nlinarith) ?_ ?_
        (split_unit_basic (b := s) (by omega))
        (Finset.mem_erase.mpr ⟨ne_of_gt hs_lt_last, hlast_mem⟩)
      · intro hmem
        have hm1 : s + 1 ∈ ns.toFinset := Finset.mem_of_mem_erase hmem
        have := hlt_s (s + 1) hm1 hbad.1.symm (by omega)
        omega
      · intro hmem
        have hm1 : s * (s + 1) ∈ ns.toFinset := Finset.mem_of_mem_erase hmem
        have := hlt_s (s * (s + 1)) hm1 hbad.2.symm (by nlinarith)
        nlinarith
  · -- Case 1: m ≠ last
    rw [← hcard]
    refine occurs_replace_pair hpos hsum hlast_mem
      (y₁ := last + 1) (y₂ := last * (last + 1))
      (by omega) (by nlinarith) (by nlinarith) ?_ ?_
      (split_unit_basic (b := last) (by omega))
      (Finset.mem_erase.mpr ⟨hm_eq, hmemS m hm_ns⟩)
    · intro hmem
      have := hle_last (last + 1) (Finset.mem_of_mem_erase hmem)
      omega
    · intro hmem
      have := hle_last (last * (last + 1)) (Finset.mem_of_mem_erase hmem)
      nlinarith

theorem occurs_le_mono {k₁ k₂ m : ℕ} (hk : 2 ≤ k₁) (hle : k₁ ≤ k₂) (h : Occurs k₁ m) :
    Occurs k₂ m := by
  induction k₂, hle using Nat.le_induction with
  | base => exact h
  | succ k hle ih => exact occurs_mono (hk.trans hle) ih

/-! ### Part 3: Pronic construction for every `m ≥ 2` -/

private def pronic (i : ℕ) : ℕ := (i + 1) * (i + 2)

private lemma pronic_strictMono : StrictMono pronic := by
  intro a b hab
  unfold pronic
  nlinarith

private lemma sum_pronic (t : ℕ) :
    ∑ i ∈ Finset.range t, (1 : ℚ) / (pronic i : ℚ) = 1 - 1 / ((t + 1 : ℕ) : ℚ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (t : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (t : ℚ) + 2 ≠ 0 := by positivity
    unfold pronic
    push_cast
    field_simp
    ring

/-- Every integer `m ≥ 2` occurs in a decomposition of length `k` with `3 ≤ k ≤ m + 1`
(van Doorn–Tang `arXiv:2512.22083v2`, Section 2). -/
theorem every_marker_occurs_bound {m : ℕ} (hm : 2 ≤ m) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ m + 1 ∧ Occurs k m := by
  let Pset : Finset ℕ := (Finset.range (m - 1)).image pronic
  have hPcard : Pset.card = m - 1 := by
    rw [Finset.card_image_of_injective _ pronic_strictMono.injective, Finset.card_range]
  have hPpos : ∀ x ∈ Pset, 1 ≤ x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    unfold pronic; nlinarith
  have hPsum : ∑ x ∈ Pset, (1 : ℚ) / (x : ℚ) = 1 - 1 / (m : ℚ) := by
    rw [Finset.sum_image (fun a _ b _ h => pronic_strictMono.injective h), sum_pronic]
    congr 2
    norm_cast
    omega
  by_cases hmP : m ∈ Pset
  · -- m = pronic q for some q < m - 1
    obtain ⟨q, hq_mem, hqm⟩ := Finset.mem_image.mp hmP
    have hq_lt : q < m - 1 := Finset.mem_range.mp hq_mem
    let S' : Finset ℕ := insert (m + 1) (insert (m * (m + 1)) Pset)
    have hm1_not : m + 1 ∉ Pset := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      rw [← hqm] at hi
      rcases lt_trichotomy i q with hlt | rfl | hgt
      · have : i + 1 ≤ q := hlt; unfold pronic at hi; nlinarith
      · unfold pronic at hi; omega
      · have : q + 1 ≤ i := hgt; unfold pronic at hi; nlinarith
    have hm2_not : m * (m + 1) ∉ Pset := by
      intro hmem
      obtain ⟨i, hi_mem, hi⟩ := Finset.mem_image.mp hmem
      have hi_lt : i < m - 1 := Finset.mem_range.mp hi_mem
      have hi_lt_m : i + 1 < m := by omega
      have hi2_le_m : i + 2 ≤ m := by omega
      unfold pronic at hi
      nlinarith
    have hcard : S'.card = m + 1 := by
      have h1 : m + 1 ∉ insert (m * (m + 1)) Pset := by
        simp [hm1_not]
        nlinarith
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hm2_not, hPcard]
      omega
    have hpos' : ∀ x ∈ S', 1 ≤ x := by
      intro x hx
      simp only [S', Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · nlinarith
      · exact hPpos x hx
    have hsum' : ∑ x ∈ S', (1 : ℚ) / (x : ℚ) = 1 := by
      have h1 : m + 1 ∉ insert (m * (m + 1)) Pset := by
        simp [hm1_not]; nlinarith
      rw [Finset.sum_insert h1, Finset.sum_insert hm2_not, hPsum]
      have := split_unit_basic (b := m) (by omega)
      push_cast at this ⊢
      linarith
    refine ⟨m + 1, by omega, le_rfl, ?_⟩
    rw [← hcard]
    exact occurs_of_finset hpos' hsum' (by simp [S', hmP])
  · -- m ∉ Pset
    let S' : Finset ℕ := insert m Pset
    have hcard : S'.card = m := by
      rw [Finset.card_insert_of_notMem hmP, hPcard]; omega
    have hpos' : ∀ x ∈ S', 1 ≤ x := by
      intro x hx
      simp only [S', Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · omega
      · exact hPpos x hx
    have hsum' : ∑ x ∈ S', (1 : ℚ) / (x : ℚ) = 1 := by
      rw [Finset.sum_insert hmP, hPsum]
      ring
    have hocc : Occurs m m := by
      have h0 : Occurs S'.card m :=
        occurs_of_finset hpos' hsum' (Finset.mem_insert_self m Pset)
      rwa [hcard] at h0
    by_cases hm3 : 3 ≤ m
    · exact ⟨m, hm3, by omega, hocc⟩
    · -- m = 2: {2, 3, 6}
      refine ⟨3, le_rfl, by omega, ?_⟩
      have hm2 : m = 2 := by omega
      subst hm2
      exact ⟨[2, 3, 6], by norm_num [Decomposition, List.pairwise_cons], by decide⟩

theorem every_marker_occurs {m : ℕ} (hm : 2 ≤ m) : ∃ k : ℕ, Occurs k m := by
  obtain ⟨k, _, _, hk⟩ := every_marker_occurs_bound hm
  exact ⟨k, hk⟩


end Erdos293
