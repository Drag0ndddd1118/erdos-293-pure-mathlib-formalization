/-
Copyright 2026 Qin Zhao (Drag0ndddd1118).
Released under the Apache License, Version 2.0 (see LICENSE).

Prime-Free Self-Dual Bracketed Divisor Tower & Collision-Eliminating Egyptian Fractions
for Erdős Problem #293 (JSP-000249) — 100% Pure Mathlib (Zero OAI Dependencies).
-/
import Erdos293Base

open scoped BigOperators

namespace Erdos293

private lemma nat_le_of_mul_le_mul_right {a b c : ℕ} (hc : 0 < c) (h : a * c ≤ b * c) :
    a ≤ b := by
  by_contra hlt
  have hba : b + 1 ≤ a := by omega
  have hmul : (b + 1) * c ≤ a * c := Nat.mul_le_mul_right c hba
  have : b * c + c ≤ a * c := by linarith
  omega

private lemma nat_mul_left_cancel {a b c : ℕ} (ha : 0 < a) (h : a * b = a * c) : b = c := by
  have h1 : b ≤ c := nat_le_of_mul_le_mul_right ha (by linarith)
  have h2 : c ≤ b := nat_le_of_mul_le_mul_right ha (by linarith)
  omega

private lemma nat_mul_right_cancel {a b c : ℕ} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h1 : a ≤ b := nat_le_of_mul_le_mul_right hc (by linarith)
  have h2 : b ≤ a := nat_le_of_mul_le_mul_right hc (by linarith)
  omega

private lemma list_le_sum_of_mem : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.sum
  | [], _, h => by cases h
  | a :: as, x, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have := list_le_sum_of_mem h'; omega

private lemma nat_lt_two_pow : ∀ b : ℕ, b < 2 ^ b
  | 0 => by decide
  | b + 1 => by
      have ih := nat_lt_two_pow b
      rw [pow_succ]
      omega

private lemma div_pos_of_mul_eq {a q M : ℕ} (hM : 0 < M) (h : a * q = M) : 0 < q := by
  cases q with
  | zero => rw [mul_zero] at h; omega
  | succ k => exact Nat.succ_pos k

private lemma div_ge_two_of_lt_mul_eq {d q M : ℕ} (hlt : d < M) (h : d * q = M) : 2 ≤ q := by
  cases q with
  | zero => rw [mul_zero] at h; omega
  | succ k =>
      cases k with
      | zero => simp at h; omega
      | succ m => omega

/-! ### Part A: Prime-Free Self-Dual Bracketed Divisor Tower (`3 ∤ M_m`, `M_m = R_m * L_m^2`) -/

def voseA (m : ℕ) : ℕ := 4 ^ m
def voseB (m : ℕ) : ℕ := 4 ^ m + 1
def voseS (m : ℕ) : ℕ := 8 * m + 8

def voseM : ℕ → ℕ
  | 0 => 256
  | m + 1 => 2 ^ voseS (m + 1) * voseA (m + 1) ^ 4 * voseB (m + 1) ^ 4 * voseM m

def voseL : ℕ → ℕ
  | 0 => 1
  | m + 1 => voseA (m + 1) ^ 4 * voseL m

def voseR : ℕ → ℕ
  | 0 => 256
  | m + 1 => 256 * voseB (m + 1) ^ 4 * voseR m

def voseCore (m : ℕ) (prev : Finset ℕ) : Finset ℕ :=
  (Finset.range (voseS m + 1)).biUnion fun s =>
    (Finset.range 5).biUnion fun t =>
      prev.image fun d => 2 ^ s * voseA m ^ (4 - t) * voseB m ^ t * d

def voseD : ℕ → Finset ℕ
  | 0 => (Finset.range 9).image (fun s => 2 ^ s)
  | m + 1 =>
      voseCore (m + 1) (voseD m) ∪ voseD m ∪ (voseD m).image (fun d => voseM (m + 1) / d)

/-- Self-dual rational bracket invariant on `[a, b]` with multiplicative gap `1 + 1 / G`:
for every rational `p / q ∈ [a, b]` (`q > 0`), there exist `d₁, d₂ ∈ D` bracketing `p / q`
with `G * d₂ ≤ (G + 1) * d₁`. -/
def CoversBracket (D : Finset ℕ) (G a b : ℕ) : Prop :=
  ∀ p q : ℕ, 0 < q → q * a ≤ p → p ≤ q * b →
    ∃ d₁ ∈ D, ∃ d₂ ∈ D, q * d₁ ≤ p ∧ p ≤ q * d₂ ∧ G * d₂ ≤ (G + 1) * d₁

lemma voseA_pos (m : ℕ) : 0 < voseA m := by
  unfold voseA; positivity

lemma voseB_pos (m : ℕ) : 0 < voseB m := by
  unfold voseB; positivity

lemma voseL_pos : ∀ m : ℕ, 0 < voseL m
  | 0 => by decide
  | m + 1 => by
      simp only [voseL]
      exact Nat.mul_pos (pow_pos (voseA_pos (m + 1)) 4) (voseL_pos m)

lemma voseR_pos : ∀ m : ℕ, 0 < voseR m
  | 0 => by decide
  | m + 1 => by
      simp only [voseR]
      exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (voseB_pos (m + 1)) 4)) (voseR_pos m)

lemma voseR_ge_256 : ∀ m : ℕ, 256 ≤ voseR m
  | 0 => by decide
  | m + 1 => by
      simp only [voseR]
      have hB : 1 ≤ voseB (m + 1) ^ 4 := Nat.one_le_pow 4 _ (voseB_pos (m + 1))
      have hR : 1 ≤ voseR m := voseR_pos m
      nlinarith

lemma voseM_pos : ∀ m : ℕ, 0 < voseM m
  | 0 => by decide
  | m + 1 => by
      simp only [voseM]
      exact Nat.mul_pos
        (Nat.mul_pos
          (Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (voseA_pos (m + 1)) 4))
          (pow_pos (voseB_pos (m + 1)) 4))
        (voseM_pos m)

lemma two_pow_voseS (m : ℕ) : 2 ^ voseS m = 256 * voseA m ^ 4 := by
  unfold voseS voseA
  have h4 : (4 : ℕ) = 2 ^ 2 := by decide
  rw [h4, ← pow_mul, ← pow_mul]
  have hexp : 8 * m + 8 = 8 + 2 * (m * 4) := by omega
  rw [hexp, pow_add]
  norm_num

lemma voseM_eq_voseR_mul_sq : ∀ m : ℕ, voseM m = voseR m * voseL m ^ 2
  | 0 => by decide
  | m + 1 => by
      simp only [voseM, voseR, voseL, two_pow_voseS (m + 1), voseM_eq_voseR_mul_sq m]
      ring

lemma voseM_div_voseL (m : ℕ) : voseM m / voseL m = voseR m * voseL m := by
  have h : voseM m = (voseR m * voseL m) * voseL m := by
    rw [voseM_eq_voseR_mul_sq m]; ring
  rw [h, Nat.mul_div_cancel _ (voseL_pos m)]

lemma two_pow_eight_sq_le_voseM : ∀ m : ℕ, 2 ^ (8 * m ^ 2) ≤ voseM m
  | 0 => by decide
  | m + 1 => by
      simp only [voseM]
      have hS : 2 ^ (8 * m + 16) = 2 ^ voseS (m + 1) :=
        congrArg (2 ^ ·) (by unfold voseS; omega)
      have hA : 2 ^ (8 * m + 8) = voseA (m + 1) ^ 4 := by
        unfold voseA
        have h4 : (4 : ℕ) = 2 ^ 2 := by decide
        rw [h4, ← pow_mul, ← pow_mul]
        exact congrArg (2 ^ ·) (by omega)
      have hB : 1 ≤ voseB (m + 1) ^ 4 := Nat.one_le_pow 4 _ (voseB_pos (m + 1))
      have hM : 2 ^ (8 * m ^ 2) ≤ voseM m := two_pow_eight_sq_le_voseM m
      have hexp : 8 * (m + 1) ^ 2 ≤ (8 * m + 16) + (8 * m + 8) + 8 * m ^ 2 := by nlinarith
      calc
        2 ^ (8 * (m + 1) ^ 2)
            ≤ 2 ^ ((8 * m + 16) + (8 * m + 8) + 8 * m ^ 2) :=
              Nat.pow_le_pow_right (by decide) hexp
        _ = 2 ^ (8 * m + 16) * 2 ^ (8 * m + 8) * 1 * 2 ^ (8 * m ^ 2) := by
              rw [pow_add, pow_add]; ring
        _ = 2 ^ voseS (m + 1) * voseA (m + 1) ^ 4 * 1 * 2 ^ (8 * m ^ 2) := by
              rw [hS, hA]
        _ ≤ 2 ^ voseS (m + 1) * voseA (m + 1) ^ 4 * voseB (m + 1) ^ 4 * voseM m :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hB) hM

lemma four_pow_mod_three : ∀ m : ℕ, 4 ^ m % 3 = 1
  | 0 => rfl
  | m + 1 => by
      rw [pow_succ, Nat.mul_mod, four_pow_mod_three m]

lemma voseB_mod_three (m : ℕ) : voseB m % 3 = 2 := by
  unfold voseB
  have h := four_pow_mod_three m
  omega

lemma two_pow_mod_three_ne_zero : ∀ n : ℕ, 2 ^ n % 3 ≠ 0
  | 0 => by decide
  | n + 1 => by
      have ih := two_pow_mod_three_ne_zero n
      rw [pow_succ, Nat.mul_mod]
      omega

lemma not_three_dvd_mul {a b : ℕ} (ha : ¬ 3 ∣ a) (hb : ¬ 3 ∣ b) : ¬ 3 ∣ a * b := by
  intro h
  have hp : Nat.Prime 3 := by decide
  rcases hp.dvd_mul.mp h with h1 | h2
  · exact ha h1
  · exact hb h2

lemma not_three_dvd_pow {a : ℕ} (ha : ¬ 3 ∣ a) : ∀ k : ℕ, ¬ 3 ∣ a ^ k
  | 0 => by rw [pow_zero]; decide
  | k + 1 => by
      rw [pow_succ]
      exact not_three_dvd_mul (not_three_dvd_pow ha k) ha

/-- Crucial 3-coprimality of the entire divisor tower: `3 ∤ M_m` for every `m : ℕ`. -/
theorem not_three_dvd_voseM : ∀ m : ℕ, ¬ 3 ∣ voseM m
  | 0 => by decide
  | m + 1 => by
      simp only [voseM]
      have h2 : ¬ 3 ∣ 2 ^ voseS (m + 1) := by
        intro hd
        exact two_pow_mod_three_ne_zero _ (Nat.mod_eq_zero_of_dvd hd)
      have hA : ¬ 3 ∣ voseA (m + 1) ^ 4 := by
        apply not_three_dvd_pow
        intro hd
        have := four_pow_mod_three (m + 1)
        have h0 := Nat.mod_eq_zero_of_dvd hd
        unfold voseA at h0
        omega
      have hB : ¬ 3 ∣ voseB (m + 1) ^ 4 := by
        apply not_three_dvd_pow
        intro hd
        have := voseB_mod_three (m + 1)
        have h0 := Nat.mod_eq_zero_of_dvd hd
        omega
      exact not_three_dvd_mul (not_three_dvd_mul (not_three_dvd_mul h2 hA) hB)
        (not_three_dvd_voseM m)

/-- Van Doorn & Tang's 13-element mod-3 decomposition of unity `D`. -/
def modThreeUnitySet : Finset ℕ :=
  {3, 6, 9, 12, 15, 18, 24, 27, 30, 45, 54, 60, 72}

lemma modThreeUnitySet_card : modThreeUnitySet.card = 13 := by decide

lemma modThreeUnitySet_dvd_three : ∀ d ∈ modThreeUnitySet, 3 ∣ d := by decide

lemma modThreeUnitySet_bounds : ∀ d ∈ modThreeUnitySet, 3 ≤ d ∧ d ≤ 72 := by decide

lemma modThreeUnitySet_ratio :
    ∀ d₁ ∈ modThreeUnitySet, ∀ d₂ ∈ modThreeUnitySet, d₂ < d₁ → 10 * d₂ ≤ 9 * d₁ := by
  decide

lemma modThreeUnitySet_sum :
    ∑ d ∈ modThreeUnitySet, ((1 : ℚ) / (d : ℚ)) = 1 := by
  unfold modThreeUnitySet
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  norm_num

/-! ### Part B: Self-Duality & Divisibility Closure of `voseD` -/

lemma mem_voseCore {k : ℕ} {prev : Finset ℕ} {s t d : ℕ}
    (hs : s ≤ voseS k) (ht : t ≤ 4) (hd : d ∈ prev) :
    2 ^ s * voseA k ^ (4 - t) * voseB k ^ t * d ∈ voseCore k prev := by
  unfold voseCore
  rw [Finset.mem_biUnion]
  refine ⟨s, Finset.mem_range.mpr (by omega), ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
  exact Finset.mem_image_of_mem _ hd

lemma voseD_subset_succ (m : ℕ) : voseD m ⊆ voseD (m + 1) := by
  intro d hd
  simp only [voseD, Finset.mem_union]
  exact Or.inl (Or.inr hd)

lemma voseD_mono {j m : ℕ} (hjm : j ≤ m) : voseD j ⊆ voseD m := by
  induction m, hjm using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih => exact ih.trans (voseD_subset_succ k)

theorem voseD_props :
    ∀ (m : ℕ), ∀ d ∈ voseD m, 1 ≤ d ∧ d ∣ voseM m ∧ voseM m / d ∈ voseD m
  | 0 => by
      intro d hd
      simp only [voseD, Finset.mem_image, Finset.mem_range] at hd
      rcases hd with ⟨s, hs, rfl⟩
      have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
      have hmul : 2 ^ s * 2 ^ (8 - s) = voseM 0 := by
        rw [← pow_add]
        have : s + (8 - s) = 8 := by omega
        rw [this]; rfl
      refine ⟨hpos, ⟨2 ^ (8 - s), hmul.symm⟩, ?_⟩
      have hdiv : voseM 0 / 2 ^ s = 2 ^ (8 - s) := by
        rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
      rw [hdiv]
      simp only [voseD, Finset.mem_image, Finset.mem_range]
      exact ⟨8 - s, by omega, rfl⟩
  | m + 1 => by
      intro w hw
      have ih := voseD_props m
      have hM_dvd : voseM m ∣ voseM (m + 1) :=
        ⟨2 ^ voseS (m + 1) * voseA (m + 1) ^ 4 * voseB (m + 1) ^ 4, by simp [voseM]; ring⟩
      simp only [voseD, Finset.mem_union] at hw
      rcases hw with (hcore | hprev) | himg
      · unfold voseCore at hcore
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hcore
        rcases hcore with ⟨s, hs, t, ht, d, hd, rfl⟩
        obtain ⟨hd_pos, hd_dvd, hd_dual⟩ := ih d hd
        have hdd' : d * (voseM m / d) = voseM m := Nat.mul_div_cancel' hd_dvd
        let w' :=
          2 ^ (voseS (m + 1) - s) * voseA (m + 1) ^ (4 - (4 - t)) *
            voseB (m + 1) ^ (4 - t) * (voseM m / d)
        have h2 : 2 ^ s * 2 ^ (voseS (m + 1) - s) = 2 ^ voseS (m + 1) := by
          rw [← pow_add]; congr 1; omega
        have hA :
            voseA (m + 1) ^ (4 - t) * voseA (m + 1) ^ (4 - (4 - t)) = voseA (m + 1) ^ 4 := by
          rw [← pow_add]; congr 1; omega
        have hB : voseB (m + 1) ^ t * voseB (m + 1) ^ (4 - t) = voseB (m + 1) ^ 4 := by
          rw [← pow_add]; congr 1; omega
        have hww' :
            (2 ^ s * voseA (m + 1) ^ (4 - t) * voseB (m + 1) ^ t * d) * w' = voseM (m + 1) := by
          dsimp only [w', voseM]
          calc
            (2 ^ s * voseA (m + 1) ^ (4 - t) * voseB (m + 1) ^ t * d) *
                (2 ^ (voseS (m + 1) - s) * voseA (m + 1) ^ (4 - (4 - t)) *
                  voseB (m + 1) ^ (4 - t) * (voseM m / d))
                = (2 ^ s * 2 ^ (voseS (m + 1) - s)) *
                    (voseA (m + 1) ^ (4 - t) * voseA (m + 1) ^ (4 - (4 - t))) *
                    (voseB (m + 1) ^ t * voseB (m + 1) ^ (4 - t)) *
                    (d * (voseM m / d)) := by ring
            _ = 2 ^ voseS (m + 1) * voseA (m + 1) ^ 4 * voseB (m + 1) ^ 4 * voseM m := by
                rw [h2, hA, hB, hdd']
        have hw_pos : 0 < 2 ^ s * voseA (m + 1) ^ (4 - t) * voseB (m + 1) ^ t * d :=
          Nat.mul_pos
            (Nat.mul_pos
              (Nat.mul_pos (Nat.two_pow_pos s) (pow_pos (voseA_pos (m + 1)) (4 - t)))
              (pow_pos (voseB_pos (m + 1)) t))
            hd_pos
        refine ⟨hw_pos, ⟨w', hww'.symm⟩, ?_⟩
        have hdiv :
            voseM (m + 1) / (2 ^ s * voseA (m + 1) ^ (4 - t) * voseB (m + 1) ^ t * d) = w' := by
          conv_lhs => rw [← hww']
          exact Nat.mul_div_cancel_left w' hw_pos
        rw [hdiv]
        simp only [voseD, Finset.mem_union]
        exact Or.inl (Or.inl (mem_voseCore (by omega) (by omega) hd_dual))
      · obtain ⟨hd_pos, hd_dvd, _⟩ := ih w hprev
        refine ⟨hd_pos, dvd_trans hd_dvd hM_dvd, ?_⟩
        simp only [voseD, Finset.mem_union]
        exact Or.inr (Finset.mem_image_of_mem _ hprev)
      · simp only [Finset.mem_image] at himg
        rcases himg with ⟨d, hd, rfl⟩
        obtain ⟨hd_pos, hd_dvd, _⟩ := ih d hd
        have hd_dvd1 : d ∣ voseM (m + 1) := dvd_trans hd_dvd hM_dvd
        have hmul : d * (voseM (m + 1) / d) = voseM (m + 1) := Nat.mul_div_cancel' hd_dvd1
        have hq_pos : 0 < voseM (m + 1) / d :=
          div_pos_of_mul_eq (voseM_pos (m + 1)) hmul
        refine ⟨hq_pos, ⟨d, by rw [mul_comm]; exact hmul.symm⟩, ?_⟩
        let q := voseM (m + 1) / d
        have hmul_q : d * q = voseM (m + 1) := hmul
        have hdiv : voseM (m + 1) / q = d := by
          rw [← hmul_q]
          exact Nat.mul_div_cancel d hq_pos
        rw [hdiv]
        simp only [voseD, Finset.mem_union]
        exact Or.inl (Or.inr hd)

lemma voseL_mem_voseD : ∀ m : ℕ, voseL m ∈ voseD m
  | 0 => by
      simp only [voseL, voseD, Finset.mem_image, Finset.mem_range]
      exact ⟨0, by decide, rfl⟩
  | m + 1 => by
      have h : voseL (m + 1) =
          2 ^ 0 * voseA (m + 1) ^ (4 - 0) * voseB (m + 1) ^ 0 * voseL m := by
        simp [voseL]
      rw [h]
      simp only [voseD, Finset.mem_union]
      exact Or.inl (Or.inl (mem_voseCore (by omega) (by decide) (voseL_mem_voseD m)))

lemma voseL_dvd_voseL {j m : ℕ} (hjm : j ≤ m) : voseL j ∣ voseL m := by
  induction m, hjm using Nat.le_induction with
  | base => exact dvd_refl _
  | succ k _ ih =>
      exact dvd_trans ih ⟨voseA (k + 1) ^ 4, by simp [voseL]; ring⟩

lemma voseL_dvd_voseM {j m : ℕ} (hjm : j ≤ m) : voseL j ∣ voseM m := by
  refine dvd_trans (voseL_dvd_voseL hjm) ?_
  exact ⟨voseR m * voseL m, by rw [voseM_eq_voseR_mul_sq m]; ring⟩

/-! ### Part C: `CoversBracket` Combinators & Self-Dual Inductive Tower -/

lemma CoversBracket.mono {D₁ D₂ : Finset ℕ} {G a b : ℕ}
    (hsub : D₁ ⊆ D₂) (h : CoversBracket D₁ G a b) : CoversBracket D₂ G a b := by
  intro p q hq ha hb
  obtain ⟨d₁, hd₁, d₂, hd₂, h1, h2, h3⟩ := h p q hq ha hb
  exact ⟨d₁, hsub hd₁, d₂, hsub hd₂, h1, h2, h3⟩

lemma CoversBracket.subinterval {D : Finset ℕ} {G a b a' b' : ℕ}
    (ha : a ≤ a') (hb : b' ≤ b) (h : CoversBracket D G a b) : CoversBracket D G a' b' := by
  intro p q hq h1 h2
  exact h p q hq (le_trans (Nat.mul_le_mul_left q ha) h1) (le_trans h2 (Nat.mul_le_mul_left q hb))

lemma CoversBracket.glue {D₁ D₂ : Finset ℕ} {G a b c e : ℕ}
    (hcb : c ≤ b) (h1 : CoversBracket D₁ G a b) (h2 : CoversBracket D₂ G c e) :
    CoversBracket (D₁ ∪ D₂) G a e := by
  intro p q hq ha he
  by_cases hpb : p ≤ q * b
  · exact (h1.mono Finset.subset_union_left) p q hq ha hpb
  · have hpc : q * c ≤ p := le_trans (Nat.mul_le_mul_left q hcb) (by omega)
    exact (h2.mono Finset.subset_union_right) p q hq hpc he

lemma CoversBracket.scale (c : ℕ) (hc : 0 < c) {D : Finset ℕ} {G a b : ℕ}
    (h : CoversBracket D G a b) :
    CoversBracket (D.image (c * ·)) G (c * a) (c * b) := by
  intro p q hq ha hb
  have hqc : 0 < q * c := Nat.mul_pos hq hc
  have ha' : (q * c) * a ≤ p := by simpa [mul_assoc] using ha
  have hb' : p ≤ (q * c) * b := by simpa [mul_assoc] using hb
  obtain ⟨d₁, hd₁, d₂, hd₂, h1, h2, h3⟩ := h p (q * c) hqc ha' hb'
  refine ⟨c * d₁, Finset.mem_image_of_mem _ hd₁, c * d₂, Finset.mem_image_of_mem _ hd₂,
    by simpa [mul_assoc] using h1, by simpa [mul_assoc] using h2, ?_⟩
  calc
    G * (c * d₂) = c * (G * d₂) := by ring
    _ ≤ c * ((G + 1) * d₁) := Nat.mul_le_mul_left c h3
    _ = (G + 1) * (c * d₁) := by ring

lemma CoversBracket.dyadic_chain {D : Finset ℕ} {G a b : ℕ}
    (hover : 2 * a ≤ b) (h : CoversBracket D G a b) :
    ∀ S : ℕ,
      CoversBracket ((Finset.range (S + 1)).biUnion fun s => D.image (fun d => 2 ^ s * d))
        G a (2 ^ S * b)
  | 0 => by
      rw [pow_zero, one_mul]
      refine h.mono ?_
      intro d hd
      rw [Finset.mem_biUnion]
      refine ⟨0, Finset.mem_range.mpr (by decide), ?_⟩
      rw [Finset.mem_image]
      exact ⟨d, hd, by simp⟩
  | S + 1 => by
      have ih := CoversBracket.dyadic_chain hover h S
      have hsc := CoversBracket.scale (2 ^ (S + 1)) (by positivity) h
      have hcb : 2 ^ (S + 1) * a ≤ 2 ^ S * b := by
        calc
          2 ^ (S + 1) * a = 2 ^ S * (2 * a) := by rw [pow_succ]; ring
          _ ≤ 2 ^ S * b := Nat.mul_le_mul_left _ hover
      refine (CoversBracket.glue hcb ih hsc).mono ?_
      intro x hx
      rw [Finset.mem_union] at hx
      rw [Finset.mem_biUnion]
      rcases hx with hx1 | hx2
      · rw [Finset.mem_biUnion] at hx1
        rcases hx1 with ⟨s, hs, hmem⟩
        exact ⟨s, Finset.mem_range.mpr (by have := Finset.mem_range.mp hs; omega), hmem⟩
      · exact ⟨S + 1, Finset.mem_range.mpr (by omega), hx2⟩

private lemma four_step_bracket {D : Finset ℕ} (A d : ℕ) (hd : d ∈ D) :
    CoversBracket
      ((Finset.range 5).biUnion fun t => D.image fun x => A ^ (4 - t) * (A + 1) ^ t * x)
      A (A ^ 4 * d) ((A + 1) ^ 4 * d) := by
  intro p q _ hlo hhi
  let mkMem : ∀ t : ℕ, t < 5 →
      A ^ (4 - t) * (A + 1) ^ t * d ∈
        (Finset.range 5).biUnion (fun u => D.image fun x => A ^ (4 - u) * (A + 1) ^ u * x) :=
    fun t ht => Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht, Finset.mem_image_of_mem _ hd⟩
  by_cases h1 : p ≤ q * (A ^ 3 * (A + 1) * d)
  · refine ⟨A ^ 4 * d, by simpa using mkMem 0 (by decide),
      A ^ 3 * (A + 1) * d, by simpa using mkMem 1 (by decide), hlo, h1, ?_⟩
    exact le_of_eq (by ring)
  · by_cases h2 : p ≤ q * (A ^ 2 * (A + 1) ^ 2 * d)
    · refine ⟨A ^ 3 * (A + 1) * d, by simpa using mkMem 1 (by decide),
        A ^ 2 * (A + 1) ^ 2 * d, by simpa using mkMem 2 (by decide), by omega, h2, ?_⟩
      exact le_of_eq (by ring)
    · by_cases h3 : p ≤ q * (A * (A + 1) ^ 3 * d)
      · refine ⟨A ^ 2 * (A + 1) ^ 2 * d, by simpa using mkMem 2 (by decide),
          A * (A + 1) ^ 3 * d, by simpa using mkMem 3 (by decide), by omega, h3, ?_⟩
        exact le_of_eq (by ring)
      · refine ⟨A * (A + 1) ^ 3 * d, by simpa using mkMem 3 (by decide),
          (A + 1) ^ 4 * d, by simpa using mkMem 4 (by decide), by omega, hhi, ?_⟩
        exact le_of_eq (by ring)

lemma CoversBracket.refine_four {D : Finset ℕ} {G a b : ℕ}
    (hG : 0 < G) (hb_mem : b ∈ D) (hcov : CoversBracket D G a b) :
    CoversBracket
      ((Finset.range 5).biUnion fun t => D.image fun d => (4 * G) ^ (4 - t) * (4 * G + 1) ^ t * d)
      (4 * G) ((4 * G) ^ 4 * a) ((4 * G + 1) ^ 4 * b) := by
  set A := 4 * G
  intro p q hq hlo hhi
  by_cases hmid : p ≤ q * (A ^ 4 * b)
  · have hqA : 0 < q * A ^ 4 := by positivity
    have hlo' : (q * A ^ 4) * a ≤ p := by simpa [mul_assoc] using hlo
    have hhi' : p ≤ (q * A ^ 4) * b := by simpa [mul_assoc] using hmid
    obtain ⟨d₁, hd₁, d₂, _, h1, h2, h3⟩ := hcov p (q * A ^ 4) hqA hlo' hhi'
    have h1' : q * (A ^ 4 * d₁) ≤ p := by simpa [mul_assoc] using h1
    have hAd₂ : A * d₂ ≤ (A + 4) * d₁ := by
      have h4 : 4 * (G * d₂) ≤ 4 * ((G + 1) * d₁) := Nat.mul_le_mul_left 4 h3
      dsimp only [A]
      linarith
    have hpoly : A ^ 3 * (A + 4) ≤ (A + 1) ^ 4 := by
      have : (A + 1) ^ 4 = A ^ 3 * (A + 4) + (6 * A ^ 2 + 4 * A + 1) := by ring
      omega
    have h2' : p ≤ q * ((A + 1) ^ 4 * d₁) := by
      calc
        p ≤ (q * A ^ 4) * d₂ := h2
        _ = (q * A ^ 3) * (A * d₂) := by ring
        _ ≤ (q * A ^ 3) * ((A + 4) * d₁) := Nat.mul_le_mul_left _ hAd₂
        _ = q * ((A ^ 3 * (A + 4)) * d₁) := by ring
        _ ≤ q * ((A + 1) ^ 4 * d₁) := Nat.mul_le_mul_left q (Nat.mul_le_mul_right d₁ hpoly)
    exact four_step_bracket A d₁ hd₁ p q hq h1' h2'
  · have hlo' : q * (A ^ 4 * b) ≤ p := by omega
    exact four_step_bracket A b hb_mem p q hq hlo' hhi

lemma CoversBracket.reflect {D : Finset ℕ} {M G a b : ℕ}
    (hM : 0 < M)
    (hD : ∀ d ∈ D, 1 ≤ d ∧ d ∣ M ∧ M / d ∈ D)
    (_ha_pos : 0 < a) (_hb_pos : 0 < b) (ha_dvd : a ∣ M) (hb_dvd : b ∣ M)
    (hcov : CoversBracket D G a b) :
    CoversBracket D G (M / b) (M / a) := by
  intro p q hq hlo hhi
  have haM : a * (M / a) = M := Nat.mul_div_cancel' ha_dvd
  have hbM : b * (M / b) = M := Nat.mul_div_cancel' hb_dvd
  have hMb_pos : 0 < M / b := div_pos_of_mul_eq hM hbM
  have hp_pos : 0 < p := lt_of_lt_of_le (Nat.mul_pos hq hMb_pos) hlo
  have hlo' : p * a ≤ q * M := by
    calc
      p * a ≤ (q * (M / a)) * a := Nat.mul_le_mul_right a hhi
      _ = q * (a * (M / a)) := by ring
      _ = q * M := by rw [haM]
  have hhi' : q * M ≤ p * b := by
    calc
      q * M = q * (b * (M / b)) := by rw [hbM]
      _ = (q * (M / b)) * b := by ring
      _ ≤ p * b := Nat.mul_le_mul_right b hlo
  obtain ⟨d₁, hd₁, d₂, hd₂, h1, h2, h3⟩ := hcov (q * M) p hp_pos hlo' hhi'
  obtain ⟨hd₁_pos, hd₁_dvd, hd₁_dual⟩ := hD d₁ hd₁
  obtain ⟨hd₂_pos, hd₂_dvd, hd₂_dual⟩ := hD d₂ hd₂
  have he₂ : d₁ * (M / d₁) = M := Nat.mul_div_cancel' hd₁_dvd
  have he₁ : d₂ * (M / d₂) = M := Nat.mul_div_cancel' hd₂_dvd
  refine ⟨M / d₂, hd₂_dual, M / d₁, hd₁_dual, ?_, ?_, ?_⟩
  · refine nat_le_of_mul_le_mul_right hd₂_pos ?_
    calc
      (q * (M / d₂)) * d₂ = q * (d₂ * (M / d₂)) := by ring
      _ = q * M := by rw [he₁]
      _ ≤ p * d₂ := h2
  · refine nat_le_of_mul_le_mul_right hd₁_pos ?_
    calc
      p * d₁ ≤ q * M := h1
      _ = q * (d₁ * (M / d₁)) := by rw [he₂]
      _ = (q * (M / d₁)) * d₁ := by ring
  · have hd12_pos : 0 < d₁ * d₂ := Nat.mul_pos hd₁_pos hd₂_pos
    refine nat_le_of_mul_le_mul_right hd12_pos ?_
    calc
      (G * (M / d₁)) * (d₁ * d₂) = (d₁ * (M / d₁)) * (G * d₂) := by ring
      _ = M * (G * d₂) := by rw [he₂]
      _ ≤ M * ((G + 1) * d₁) := Nat.mul_le_mul_left M h3
      _ = (d₂ * (M / d₂)) * ((G + 1) * d₁) := by rw [he₁]
      _ = ((G + 1) * (M / d₂)) * (d₁ * d₂) := by ring

theorem vose_covers_plateau :
    ∀ m : ℕ, CoversBracket (voseD m) (4 ^ m) (voseL m) (voseM m / voseL m)
  | 0 => by
      simp only [pow_zero, voseL, voseM, Nat.div_one]
      have hbase : CoversBracket ({1, 2} : Finset ℕ) 1 1 2 := by
        intro p q _ h1 h2
        exact ⟨1, by decide, 2, by decide, by simpa using h1, h2, by decide⟩
      have hchain := CoversBracket.dyadic_chain (by decide : 2 * 1 ≤ 2) hbase 7
      have htop : 2 ^ 7 * 2 = 256 := by decide
      rw [htop] at hchain
      refine hchain.mono ?_
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with ⟨s, hs, d, rfl | rfl, rfl⟩
      · simp only [mul_one, voseD, Finset.mem_image, Finset.mem_range]
        exact ⟨s, by omega, rfl⟩
      · have : 2 ^ s * 2 = 2 ^ (s + 1) := by rw [pow_succ]
        rw [this]
        simp only [voseD, Finset.mem_image, Finset.mem_range]
        exact ⟨s + 1, by omega, rfl⟩
  | m + 1 => by
      have ih := vose_covers_plateau m
      have hb_mem : voseM m / voseL m ∈ voseD m :=
        (voseD_props m (voseL m) (voseL_mem_voseD m)).2.2
      have href := CoversBracket.refine_four (by positivity : 0 < 4 ^ m) hb_mem ih
      have hG_eq : 4 * 4 ^ m = 4 ^ (m + 1) := by rw [pow_succ]; ring
      have hA_eq : 4 * 4 ^ m = voseA (m + 1) := by unfold voseA; exact hG_eq
      have hB_eq : 4 * 4 ^ m + 1 = voseB (m + 1) := by unfold voseB; rw [hG_eq]
      have hover :
          2 * ((4 * 4 ^ m) ^ 4 * voseL m) ≤ (4 * 4 ^ m + 1) ^ 4 * (voseM m / voseL m) := by
        rw [hB_eq, hA_eq, voseM_div_voseL m]
        have hAB : voseA (m + 1) ^ 4 ≤ voseB (m + 1) ^ 4 := by
          apply Nat.pow_le_pow_left
          unfold voseA voseB; omega
        have hR : 2 ≤ voseR m := le_trans (by decide) (voseR_ge_256 m)
        calc
          2 * (voseA (m + 1) ^ 4 * voseL m)
              = voseA (m + 1) ^ 4 * (2 * voseL m) := by ring
          _ ≤ voseB (m + 1) ^ 4 * (voseR m * voseL m) :=
              Nat.mul_le_mul hAB (Nat.mul_le_mul_right _ hR)
      have hdyad := CoversBracket.dyadic_chain hover href (voseS (m + 1))
      have hlo_eq : (4 * 4 ^ m) ^ 4 * voseL m = voseL (m + 1) := by
        rw [hA_eq]; rfl
      have hhi_eq :
          2 ^ voseS (m + 1) * ((4 * 4 ^ m + 1) ^ 4 * (voseM m / voseL m)) =
            voseM (m + 1) / voseL (m + 1) := by
        rw [hB_eq, voseM_div_voseL m, voseM_div_voseL (m + 1), two_pow_voseS (m + 1)]
        simp only [voseR, voseL]
        ring
      rw [hlo_eq, hhi_eq, hG_eq] at hdyad
      refine hdyad.mono ?_
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hx
      rcases hx with ⟨s, hs, y, ⟨t, ht, d, hd, rfl⟩, rfl⟩
      change 2 ^ s * (voseA (m + 1) ^ (4 - t) * voseB (m + 1) ^ t * d) ∈ voseD (m + 1)
      have hmul :
          2 ^ s * (voseA (m + 1) ^ (4 - t) * voseB (m + 1) ^ t * d) =
            2 ^ s * voseA (m + 1) ^ (4 - t) * voseB (m + 1) ^ t * d := by ring
      rw [hmul]
      simp only [voseD, Finset.mem_union]
      exact Or.inl (Or.inl (mem_voseCore (by omega) (by omega) hd))

lemma voseL_succ_le_plateau (j : ℕ) : voseL (j + 1) ≤ voseM j / voseL j := by
  rw [voseM_div_voseL j]
  simp only [voseL]
  apply Nat.mul_le_mul_right
  cases j with
  | zero => decide
  | succ k =>
      simp only [voseR]
      have hA : voseA (k + 1 + 1) ^ 4 = 256 * voseA (k + 1) ^ 4 := by
        unfold voseA
        rw [pow_succ]
        ring
      rw [hA]
      have hAB : voseA (k + 1) ^ 4 ≤ voseB (k + 1) ^ 4 :=
        Nat.pow_le_pow_left (by unfold voseA voseB; omega) 4
      have hR : 1 ≤ voseR k := voseR_pos k
      calc
        256 * voseA (k + 1) ^ 4 = 256 * voseA (k + 1) ^ 4 * 1 := by ring
        _ ≤ 256 * voseB (k + 1) ^ 4 * voseR k :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 256 hAB) hR

theorem vose_covers_lower_rung {j m : ℕ} (hjm : j < m) :
    CoversBracket (voseD m) (4 ^ j) (voseL j) (voseL (j + 1)) := by
  have hplat := vose_covers_plateau j
  have hsub := CoversBracket.subinterval le_rfl (voseL_succ_le_plateau j) hplat
  exact hsub.mono (voseD_mono (le_of_lt hjm))

theorem vose_covers_upper_rung {j m : ℕ} (hjm : j < m) :
    CoversBracket (voseD m) (4 ^ j) (voseM m / voseL (j + 1)) (voseM m / voseL j) := by
  exact CoversBracket.reflect (voseM_pos m) (voseD_props m)
    (voseL_pos j) (voseL_pos (j + 1))
    (voseL_dvd_voseM (le_of_lt hjm)) (voseL_dvd_voseM hjm)
    (vose_covers_lower_rung hjm)

/-! ### Part D: Uniform Strict-Contraction Rung Descent & `20 * K + 9` Divisor Expansion -/

lemma CoversBracket.step_strict {D : Finset ℕ} {G a b x : ℕ}
    (hG : 1 ≤ G) (_ha : 1 ≤ a) (hcov : CoversBracket D G a b)
    (hx_lo : a ≤ x) (hx_hi : x ≤ b) :
    ∃ d ∈ D, d ≤ x ∧ x - d < d ∧ (G + 1) * (x - d) < x := by
  obtain ⟨d₁, hd₁, d₂, hd₂, h1, h2, h3⟩ :=
    hcov x 1 zero_lt_one (by simpa using hx_lo) (by simpa using hx_hi)
  simp only [one_mul] at h1 h2
  by_cases hEq : x = d₂
  · subst hEq
    refine ⟨x, hd₂, le_rfl, ?_, ?_⟩
    · omega
    · simp; omega
  · have hlt : x < d₂ := lt_of_le_of_ne h2 hEq
    have hGx : G * x < (G + 1) * d₁ :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hlt (by omega)) h3
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
    refine ⟨d₁, hd₁, h1, ?_, ?_⟩
    · rw [Nat.add_sub_cancel_left]
      nlinarith
    · rw [Nat.add_sub_cancel_left]
      nlinarith

lemma descent_steps {D : Finset ℕ} {G a b : ℕ}
    (hG : 1 ≤ G) (ha : 1 ≤ a) (hcov : CoversBracket D G a b) :
    ∀ (t : ℕ) {x bound : ℕ}, x < bound → x ≤ b →
      ∃ (ds : List ℕ) (r : ℕ),
        ds.length ≤ t ∧
        (∀ d ∈ ds, d ∈ D) ∧
        ds.Pairwise (· > ·) ∧
        (∀ d ∈ ds, d < bound) ∧
        (∀ d ∈ ds, r < d) ∧
        ds.sum + r = x ∧
        (r < a ∨ (G + 1) ^ t * r ≤ x)
  | 0, x, _bound, _, _ =>
      ⟨[], x, le_rfl, by simp, List.Pairwise.nil, by simp, by simp, by simp, Or.inr (by simp)⟩
  | t + 1, x, bound, hxb, hx_hi => by
      by_cases hxa : x < a
      · exact ⟨[], x, by simp, by simp, List.Pairwise.nil, by simp, by simp, by simp, Or.inl hxa⟩
      · have hx_lo : a ≤ x := by omega
        obtain ⟨d, hdD, hdx, hrem_lt_d, hcontr⟩ :=
          CoversBracket.step_strict hG ha hcov hx_lo hx_hi
        set x₁ := x - d
        have hx₁_hi : x₁ ≤ b := by omega
        obtain ⟨ds₁, r, hlen, hmem, hpw, hlt_d, hr_lt, hsum, hor⟩ :=
          descent_steps hG ha hcov t hrem_lt_d hx₁_hi
        refine ⟨d :: ds₁, r, by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hdD
          · exact hmem y hy'
        · exact List.pairwise_cons.mpr ⟨fun y hy => hlt_d y hy, hpw⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · exact lt_trans (hlt_d y hy') (by omega)
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · exact hr_lt y hy'
        · simp only [List.sum_cons]
          omega
        · rcases hor with hra | hpow
          · exact Or.inl hra
          · right
            calc
              (G + 1) ^ (t + 1) * r = (G + 1) * ((G + 1) ^ t * r) := by rw [pow_succ']; ring
              _ ≤ (G + 1) * x₁ := Nat.mul_le_mul_left _ hpow
              _ ≤ x := le_of_lt hcontr

lemma descent_rung {D : Finset ℕ} {G a b t x bound : ℕ}
    (hG : 1 ≤ G) (ha : 1 ≤ a) (hcov : CoversBracket D G a b)
    (ht : b ≤ (G + 1) ^ t * a) (hxb : x < bound) (hx_lt_b : x < b) :
    ∃ (ds : List ℕ) (r : ℕ),
      ds.length ≤ t ∧
      (∀ d ∈ ds, d ∈ D) ∧
      ds.Pairwise (· > ·) ∧
      (∀ d ∈ ds, d < bound) ∧
      (∀ d ∈ ds, r < d) ∧
      ds.sum + r = x ∧
      r < a := by
  obtain ⟨ds, r, hlen, hmem, hpw, hlt, hr_lt, hsum, hor⟩ :=
    descent_steps hG ha hcov t hxb (le_of_lt hx_lt_b)
  refine ⟨ds, r, hlen, hmem, hpw, hlt, hr_lt, hsum, ?_⟩
  rcases hor with hra | hpow
  · exact hra
  · have hlt_mul : (G + 1) ^ t * r < (G + 1) ^ t * a :=
      lt_of_le_of_lt hpow (lt_of_lt_of_le hx_lt_b ht)
    by_contra hge
    have hle : (G + 1) ^ t * a ≤ (G + 1) ^ t * r := Nat.mul_le_mul_left _ (by omega)
    omega

private lemma compose_stage {D : Finset ℕ} {t₁ t₂ x bound a₂ : ℕ}
    {ds₁ : List ℕ} {r₁ : ℕ}
    (hlen₁ : ds₁.length ≤ t₁)
    (hmem₁ : ∀ d ∈ ds₁, d ∈ D)
    (hpw₁ : ds₁.Pairwise (· > ·))
    (hbound₁ : ∀ d ∈ ds₁, d < bound)
    (hr₁_lt : ∀ d ∈ ds₁, r₁ < d)
    (hsum₁ : ds₁.sum + r₁ = x)
    (hr₁_bound : r₁ < bound)
    (hstage₂ :
      ∃ (ds₂ : List ℕ) (r₂ : ℕ),
        ds₂.length ≤ t₂ ∧
        (∀ d ∈ ds₂, d ∈ D) ∧
        ds₂.Pairwise (· > ·) ∧
        (∀ d ∈ ds₂, d < r₁ + 1) ∧
        (∀ d ∈ ds₂, r₂ < d) ∧
        ds₂.sum + r₂ = r₁ ∧
        r₂ < a₂) :
    ∃ (ds : List ℕ) (r₂ : ℕ),
      ds.length ≤ t₁ + t₂ ∧
      (∀ d ∈ ds, d ∈ D) ∧
      ds.Pairwise (· > ·) ∧
      (∀ d ∈ ds, d < bound) ∧
      (∀ d ∈ ds, r₂ < d) ∧
      ds.sum + r₂ = x ∧
      r₂ < a₂ := by
  obtain ⟨ds₂, r₂, hlen₂, hmem₂, hpw₂, hbound₂, hr₂_lt, hsum₂, hr₂_a₂⟩ := hstage₂
  refine ⟨ds₁ ++ ds₂, r₂, ?_, ?_, ?_, ?_, ?_, ?_, hr₂_a₂⟩
  · rw [List.length_append]; omega
  · intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact hmem₁ d h1
    · exact hmem₂ d h2
  · refine List.pairwise_append.mpr ⟨hpw₁, hpw₂, ?_⟩
    intro d₁ hd₁ d₂ hd₂
    have h1 := hr₁_lt d₁ hd₁
    have h2 := hbound₂ d₂ hd₂
    omega
  · intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · exact hbound₁ d h1
    · have := hbound₂ d h2
      omega
  · intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · have := hr₁_lt d h1
      omega
    · exact hr₂_lt d h2
  · rw [List.sum_append]; omega

private lemma rung_ratio_le_eight (j : ℕ) : voseA (j + 1) ^ 4 ≤ (4 ^ j + 1) ^ 8 := by
  cases j with
  | zero => decide
  | succ k =>
      unfold voseA
      have hexp : (4 ^ (k + 1 + 1)) ^ 4 ≤ (4 ^ (k + 1)) ^ 8 := by
        rw [← pow_mul, ← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        omega
      exact le_trans hexp (Nat.pow_le_pow_left (by omega) 8)

private lemma voseB_pow_four_le (k : ℕ) : voseB (k + 1) ^ 4 ≤ 4 * voseA (k + 1) ^ 4 := by
  unfold voseB voseA
  have hA : 4 ≤ 4 ^ (k + 1) := by
    calc (4 : ℕ) = 4 ^ 1 := by decide
      _ ≤ 4 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hA
  rw [hd]
  have hid :
      4 * (4 + d) ^ 4 =
        (4 + d + 1) ^ 4 + (3 * d ^ 4 + 44 * d ^ 3 + 234 * d ^ 2 + 524 * d + 399) := by
    ring
  omega

private lemma voseR_le_two_pow : ∀ m : ℕ, voseR m ≤ 2 ^ (4 * m ^ 2 + 14 * m + 8)
  | 0 => by decide
  | m + 1 => by
      simp only [voseR]
      have ih := voseR_le_two_pow m
      have hB := voseB_pow_four_le m
      have h256 : 256 * (4 * voseA (m + 1) ^ 4) = 2 ^ (8 * m + 18) := by
        unfold voseA
        have h4 : (4 : ℕ) = 2 ^ 2 := by decide
        rw [h4, ← pow_mul, ← pow_mul]
        have h8 : (256 : ℕ) = 2 ^ 8 := by decide
        rw [h8, ← pow_add, ← pow_add]
        congr 1; omega
      have hexp : (8 * m + 18) + (4 * m ^ 2 + 14 * m + 8) = 4 * (m + 1) ^ 2 + 14 * (m + 1) + 8 := by
        ring
      calc
        256 * voseB (m + 1) ^ 4 * voseR m
            ≤ 256 * (4 * voseA (m + 1) ^ 4) * 2 ^ (4 * m ^ 2 + 14 * m + 8) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 256 hB) ih
        _ = 2 ^ (8 * m + 18) * 2 ^ (4 * m ^ 2 + 14 * m + 8) := by rw [h256]
        _ = 2 ^ (4 * (m + 1) ^ 2 + 14 * (m + 1) + 8) := by rw [← pow_add, hexp]

private lemma plateau_ratio_le {K : ℕ} (hK : 1 ≤ K) :
    voseM K / voseL K ≤ (4 ^ K + 1) ^ (2 * K + 11) * voseL K := by
  rw [voseM_div_voseL K]
  apply Nat.mul_le_mul_right
  have h1 := voseR_le_two_pow K
  have h2 : 4 * K ^ 2 + 14 * K + 8 ≤ 2 * K * (2 * K + 11) := by nlinarith
  have h3 : 2 ^ (2 * K * (2 * K + 11)) = (4 ^ K) ^ (2 * K + 11) := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [h4, ← pow_mul, ← pow_mul, mul_assoc]
  calc
    voseR K ≤ 2 ^ (4 * K ^ 2 + 14 * K + 8) := h1
    _ ≤ 2 ^ (2 * K * (2 * K + 11)) := Nat.pow_le_pow_right (by decide) h2
    _ = (4 ^ K) ^ (2 * K + 11) := h3
    _ ≤ (4 ^ K + 1) ^ (2 * K + 11) := Nat.pow_le_pow_left (by omega) _

private lemma descent_upper_ladder (K : ℕ) :
    ∀ (j : ℕ), j ≤ K → ∀ {x bound : ℕ}, x < bound → x < voseM K / voseL 0 →
      ∃ (ds : List ℕ) (r : ℕ),
        ds.length ≤ 8 * j ∧
        (∀ d ∈ ds, d ∈ voseD K) ∧
        ds.Pairwise (· > ·) ∧
        (∀ d ∈ ds, d < bound) ∧
        (∀ d ∈ ds, r < d) ∧
        ds.sum + r = x ∧
        r < voseM K / voseL j
  | 0, _, x, _bound, _hxb, hx0 =>
      ⟨[], x, le_rfl, by simp, List.Pairwise.nil, by simp, by simp, by simp, hx0⟩
  | j + 1, hjK, x, bound, hxb, hx0 => by
      obtain ⟨ds₁, r₁, hlen₁, hmem₁, hpw₁, hbound₁, hr₁_lt, hsum₁, hr₁_j⟩ :=
        descent_upper_ladder K j (le_of_lt hjK) hxb hx0
      have hr₁_bound : r₁ < bound := by omega
      have hcov := vose_covers_upper_rung hjK
      have ha_pos : 1 ≤ voseM K / voseL (j + 1) :=
        div_pos_of_mul_eq (voseM_pos K) (Nat.mul_div_cancel' (voseL_dvd_voseM hjK))
      have hratio : voseM K / voseL j ≤ (4 ^ j + 1) ^ 8 * (voseM K / voseL (j + 1)) := by
        have hdvd := voseL_dvd_voseM hjK
        have hmul : voseL j * (voseA (j + 1) ^ 4 * (voseM K / voseL (j + 1))) = voseM K := by
          calc
            voseL j * (voseA (j + 1) ^ 4 * (voseM K / voseL (j + 1)))
                = voseL (j + 1) * (voseM K / voseL (j + 1)) := by simp [voseL]; ring
            _ = voseM K := Nat.mul_div_cancel' hdvd
        have hdiv : voseM K / voseL j = voseA (j + 1) ^ 4 * (voseM K / voseL (j + 1)) := by
          conv_lhs => rw [← hmul]
          exact Nat.mul_div_cancel_left _ (voseL_pos j)
        rw [hdiv]
        exact Nat.mul_le_mul_right _ (rung_ratio_le_eight j)
      have hstep := descent_rung (Nat.one_le_pow j 4 (by decide)) ha_pos hcov hratio
        (Nat.lt_succ_self r₁) hr₁_j
      obtain ⟨ds, r₂, hlen, hmem, hpw, hbound, hr₂_lt, hsum, hr₂_end⟩ :=
        compose_stage hlen₁ hmem₁ hpw₁ hbound₁ hr₁_lt hsum₁ hr₁_bound hstep
      exact ⟨ds, r₂, by omega, hmem, hpw, hbound, hr₂_lt, hsum, hr₂_end⟩

private lemma descent_lower_ladder (K : ℕ) :
    ∀ (j : ℕ), j ≤ K → ∀ {x bound : ℕ}, x < bound → x < voseL j →
      ∃ (ds : List ℕ) (r : ℕ),
        ds.length ≤ 8 * j ∧
        (∀ d ∈ ds, d ∈ voseD K) ∧
        ds.Pairwise (· > ·) ∧
        (∀ d ∈ ds, d < bound) ∧
        (∀ d ∈ ds, r < d) ∧
        ds.sum + r = x ∧
        r < voseL 0
  | 0, _, x, _bound, _, hx0 =>
      ⟨[], x, le_rfl, by simp, List.Pairwise.nil, by simp, by simp, by simp, hx0⟩
  | j + 1, hjK, x, bound, hxb, hxj1 => by
      have hcov := vose_covers_lower_rung hjK
      have hratio : voseL (j + 1) ≤ (4 ^ j + 1) ^ 8 * voseL j :=
        Nat.mul_le_mul_right _ (rung_ratio_le_eight j)
      obtain ⟨ds₁, r₁, hlen₁, hmem₁, hpw₁, hbound₁, hr₁_lt, hsum₁, hr₁_j⟩ :=
        descent_rung (Nat.one_le_pow j 4 (by decide)) (voseL_pos j) hcov hratio hxb hxj1
      have hr₁_bound : r₁ < bound := by omega
      have htail := descent_lower_ladder K j (le_of_lt hjK) (Nat.lt_succ_self r₁) hr₁_j
      obtain ⟨ds, r₂, hlen, hmem, hpw, hbound, hr₂_lt, hsum, hr₂_0⟩ :=
        compose_stage hlen₁ hmem₁ hpw₁ hbound₁ hr₁_lt hsum₁ hr₁_bound htail
      exact ⟨ds, r₂, by omega, hmem, hpw, hbound, hr₂_lt, hsum, hr₂_0⟩

/-- **Main Prime-Free Divisor Tower Expansion Theorem**:
For every `K ≥ 1` and every `0 ≤ x < voseM K`, `x` is the sum of at most `20 * K + 9`
strictly decreasing proper divisors of `voseM K`. -/
theorem vose_divisor_sum {K : ℕ} (hK : 1 ≤ K) {x : ℕ} (hx : x < voseM K) :
    ∃ ds : List ℕ,
      ds.length ≤ 20 * K + 9 ∧
      (∀ d ∈ ds, 1 ≤ d ∧ d < voseM K ∧ d ∣ voseM K) ∧
      ds.Pairwise (· > ·) ∧
      ds.sum = x := by
  have hx0 : x < voseM K / voseL 0 := by simpa [voseL] using hx
  obtain ⟨ds₁, r₁, hlen₁, hmem₁, hpw₁, hbound₁, hr₁_lt, hsum₁, hr₁_plat⟩ :=
    descent_upper_ladder K K le_rfl hx hx0
  have hr₁_bound : r₁ < voseM K := by omega
  have hplat_step :=
    descent_rung (Nat.one_le_pow K 4 (by decide)) (voseL_pos K)
      (vose_covers_plateau K) (plateau_ratio_le hK) (Nat.lt_succ_self r₁) hr₁_plat
  obtain ⟨ds₂, r₂, hlen₂, hmem₂, hpw₂, hbound₂, hr₂_lt, hsum₂, hr₂_low⟩ :=
    compose_stage hlen₁ hmem₁ hpw₁ hbound₁ hr₁_lt hsum₁ hr₁_bound hplat_step
  have hr₂_bound : r₂ < voseM K := by omega
  have hlow_step := descent_lower_ladder K K le_rfl (Nat.lt_succ_self r₂) hr₂_low
  obtain ⟨ds, r₃, hlen, hmem, hpw, hbound, _, hsum, hr₃_0⟩ :=
    compose_stage hlen₂ hmem₂ hpw₂ hbound₂ hr₂_lt hsum₂ hr₂_bound hlow_step
  have hr₃_eq : r₃ = 0 := by
    simp only [voseL] at hr₃_0
    omega
  refine ⟨ds, by omega, ?_, hpw, by omega⟩
  intro d hd
  obtain ⟨hd_pos, hd_dvd, _⟩ := voseD_props K d (hmem d hd)
  exact ⟨hd_pos, hbound d hd, hd_dvd⟩

/-! ### Part E: Vose Short Egyptian Fractions, Mod-3 Collision Elimination & Super-Factorial Bound -/

private lemma scaled_divisor_finset {M c x L : ℕ}
    (_hM : 0 < M) (hc : 1 ≤ c)
    {ds : List ℕ}
    (hlen : ds.length ≤ L)
    (hprops : ∀ d ∈ ds, 1 ≤ d ∧ d < M ∧ d ∣ M)
    (hpw : ds.Pairwise (· > ·))
    (hsum : ds.sum = x) :
    let U : Finset ℕ := ds.toFinset.image (fun d => c * (M / d))
    U.card ≤ L ∧
    (∀ u ∈ U, 2 ≤ u) ∧
    (∀ u ∈ U, (c = 1 → u ≤ M ∧ u ∣ M) ∧ (x < c → M < u)) ∧
    (∀ u ∈ U, ¬ 3 ∣ M → ¬ 3 ∣ c → ¬ 3 ∣ u) ∧
    (c = 1 → ∀ m : ℕ, m ∈ U ↔ ∃ d ∈ ds, M / d = m) ∧
    ∑ u ∈ U, (1 : ℚ) / (u : ℚ) = (x : ℚ) / ((c * M : ℕ) : ℚ) := by
  intro U
  have hnd : ds.Nodup := hpw.imp (fun {a b} hab => ne_of_gt hab)
  have hinj_on : ∀ a ∈ ds.toFinset, ∀ b ∈ ds.toFinset,
      c * (M / a) = c * (M / b) → a = b := by
    intro a ha b hb heq
    obtain ⟨_ha_pos, ha_lt, ha_dvd⟩ := hprops a (List.mem_toFinset.mp ha)
    obtain ⟨_, _, hb_dvd⟩ := hprops b (List.mem_toFinset.mp hb)
    have hq_eq : M / a = M / b := nat_mul_left_cancel hc heq
    have haM : a * (M / a) = M := Nat.mul_div_cancel' ha_dvd
    have hbM : b * (M / b) = M := Nat.mul_div_cancel' hb_dvd
    have hqa_pos : 0 < M / a := div_pos_of_mul_eq _hM haM
    refine nat_mul_right_cancel hqa_pos ?_
    rw [haM, hq_eq, hbM]
  have hcard : U.card ≤ L := by
    calc
      U.card ≤ ds.toFinset.card := Finset.card_image_le
      _ = ds.length := List.toFinset_card_of_nodup hnd
      _ ≤ L := hlen
  have hge2 : ∀ u ∈ U, 2 ≤ u := by
    intro u hu
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_hd_pos, hd_lt, hd_dvd⟩ := hprops d (List.mem_toFinset.mp hd)
    have hdM : d * (M / d) = M := Nat.mul_div_cancel' hd_dvd
    have hqd_ge2 : 2 ≤ M / d := div_ge_two_of_lt_mul_eq hd_lt hdM
    nlinarith
  have hrange : ∀ u ∈ U, (c = 1 → u ≤ M ∧ u ∣ M) ∧ (x < c → M < u) := by
    intro u hu
    obtain ⟨d, hd_mem, rfl⟩ := Finset.mem_image.mp hu
    have hd_ds := List.mem_toFinset.mp hd_mem
    obtain ⟨hd_pos, hd_lt, hd_dvd⟩ := hprops d hd_ds
    have hdM : d * (M / d) = M := Nat.mul_div_cancel' hd_dvd
    constructor
    · rintro rfl
      simp only [one_mul]
      refine ⟨?_, ⟨d, by rw [mul_comm]; exact hdM.symm⟩⟩
      calc M / d ≤ d * (M / d) := Nat.le_mul_of_pos_left _ hd_pos
        _ = M := hdM
    · intro hxc
      have hd_le_x : d ≤ x := by
        rw [← hsum]
        exact list_le_sum_of_mem hd_ds
      have hd_lt_c : d < c := lt_of_le_of_lt hd_le_x hxc
      have hqd_pos : 0 < M / d := div_pos_of_mul_eq _hM hdM
      calc
        M = d * (M / d) := hdM.symm
        _ < c * (M / d) := Nat.mul_lt_mul_of_pos_right hd_lt_c hqd_pos
  have hmod3 : ∀ u ∈ U, ¬ 3 ∣ M → ¬ 3 ∣ c → ¬ 3 ∣ u := by
    intro u hu hM3 hc3
    obtain ⟨d, hd_mem, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨_, _, hd_dvd⟩ := hprops d (List.mem_toFinset.mp hd_mem)
    have hq_dvd : M / d ∣ M := ⟨d, by rw [mul_comm]; exact (Nat.mul_div_cancel' hd_dvd).symm⟩
    have hq3 : ¬ 3 ∣ M / d := fun h => hM3 (dvd_trans h hq_dvd)
    exact not_three_dvd_mul hc3 hq3
  have hmem_iff : c = 1 → ∀ m : ℕ, m ∈ U ↔ ∃ d ∈ ds, M / d = m := by
    rintro rfl m
    simp only [U, one_mul, Finset.mem_image, List.mem_toFinset]
  have hsum_U : ∑ u ∈ U, (1 : ℚ) / (u : ℚ) = (x : ℚ) / ((c * M : ℕ) : ℚ) := by
    rw [Finset.sum_image hinj_on]
    have hsum_toFinset : ∑ d ∈ ds.toFinset, d = x := by
      rw [← hsum]
      simpa using List.sum_toFinset (id : ℕ → ℕ) hnd
    have hterm : ∀ d ∈ ds.toFinset,
        (1 : ℚ) / ((c * (M / d) : ℕ) : ℚ) = (d : ℚ) / ((c * M : ℕ) : ℚ) := by
      intro d hd
      obtain ⟨_hd_pos, hd_lt, hd_dvd⟩ := hprops d (List.mem_toFinset.mp hd)
      have hdM : d * (M / d) = M := Nat.mul_div_cancel' hd_dvd
      have hqd_pos : 0 < M / d := div_pos_of_mul_eq _hM hdM
      have hM_pos' : 0 < M := by omega
      have h1 : ((c * (M / d) : ℕ) : ℚ) ≠ 0 := by positivity
      have h2 : ((c * M : ℕ) : ℚ) ≠ 0 := by positivity
      rw [div_eq_div_iff h1 h2]
      have hmulN : (c * M : ℕ) = d * (c * (M / d)) := by
        calc c * M = c * (d * (M / d)) := by rw [hdM]
          _ = d * (c * (M / d)) := by ring
      have hmulQ : ((c * M : ℕ) : ℚ) = (d : ℚ) * ((c * (M / d) : ℕ) : ℚ) := by
        exact_mod_cast hmulN
      linarith
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum, hsum_toFinset]
  exact ⟨hcard, hge2, hrange, hmod3, hmem_iff, hsum_U⟩

/-- Short Egyptian fraction expansion of `a / b` (`1 ≤ a < b < voseM K`) in `≤ 40 * K + 18` terms. -/
theorem vose_fraction_tower {K a b : ℕ}
    (hK : 1 ≤ K) (ha : 1 ≤ a) (hab : a < b) (hbM : b < voseM K) :
    ∃ (U V : Finset ℕ),
      Disjoint U V ∧
      U.card + V.card ≤ 40 * K + 18 ∧
      (∀ u ∈ U, 2 ≤ u ∧ u ≤ voseM K ∧ u ∣ voseM K ∧ ¬ 3 ∣ u) ∧
      (∀ v ∈ V, voseM K < v ∧ (¬ 3 ∣ b → ¬ 3 ∣ v)) ∧
      ∑ x ∈ U ∪ V, (1 : ℚ) / (x : ℚ) = (a : ℚ) / (b : ℚ) := by
  set M := voseM K
  have hM_pos : 0 < M := voseM_pos K
  have hM3 : ¬ 3 ∣ M := not_three_dvd_voseM K
  let q : ℕ := (a * M) / b
  let e : ℕ := (a * M) % b
  have hdiv_eq : b * q + e = a * M := Nat.div_add_mod (a * M) b
  have hq_lt : q < M := by
    by_contra hge
    have hMq : M ≤ q := by omega
    have h1 : b * M ≤ b * q := Nat.mul_le_mul_left b hMq
    have h2 : a * M < b * M := Nat.mul_lt_mul_of_pos_right hab hM_pos
    omega
  have he_lt_b : e < b := Nat.mod_lt (a * M) (by omega)
  have he_lt_M : e < M := lt_trans he_lt_b hbM
  obtain ⟨ds_q, hlen_q, hprop_q, hpw_q, hsum_q⟩ := vose_divisor_sum hK hq_lt
  obtain ⟨ds_e, hlen_e, hprop_e, hpw_e, hsum_e⟩ := vose_divisor_sum hK he_lt_M
  obtain ⟨hU_card, hU_ge2, hU_rng, hU_3, _, hU_sum⟩ :=
    scaled_divisor_finset hM_pos (c := 1) le_rfl hlen_q hprop_q hpw_q hsum_q
  obtain ⟨hV_card, _, hV_rng, hV_3, _, hV_sum⟩ :=
    scaled_divisor_finset hM_pos (c := b) (by omega) hlen_e hprop_e hpw_e hsum_e
  set U : Finset ℕ := ds_q.toFinset.image (fun d => 1 * (M / d))
  set V : Finset ℕ := ds_e.toFinset.image (fun d => b * (M / d))
  have hdisj : Disjoint U V := by
    rw [Finset.disjoint_left]
    intro x hxU hxV
    have h1 := (hU_rng x hxU).1 rfl
    have h2 := (hV_rng x hxV).2 he_lt_b
    omega
  refine ⟨U, V, hdisj, by omega, ?_, ?_, ?_⟩
  · intro u hu
    exact ⟨hU_ge2 u hu, ((hU_rng u hu).1 rfl).1, ((hU_rng u hu).1 rfl).2,
      hU_3 u hu hM3 (by decide)⟩
  · intro v hv
    exact ⟨(hV_rng v hv).2 he_lt_b, fun hb3 => hV_3 v hv hM3 hb3⟩
  · rw [Finset.sum_union hdisj, hU_sum, hV_sum]
    simp only [one_mul]
    have hb_pos : 0 < b := by omega
    have hb0 : (b : ℚ) ≠ 0 := by positivity
    have hM0 : (M : ℚ) ≠ 0 := by positivity
    have hdivQ : (b : ℚ) * (q : ℚ) + (e : ℚ) = (a : ℚ) * (M : ℚ) := by exact_mod_cast hdiv_eq
    push_cast
    field_simp
    linarith

/-- **Vose's `O(√log b)` Short Egyptian-Fraction Theorem**:
There exists an explicit constant `C > 0` such that every fraction `a / b ∈ (0, 1)` expands into
at most `C * √(log b) + C` distinct unit fractions. -/
theorem voseEgyptianBound :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℕ, 1 ≤ a → a < b →
      ∃ S : Finset ℕ,
        (∀ x ∈ S, 1 ≤ x) ∧
        (S.card : ℝ) ≤ C * Real.sqrt (Real.log (b : ℝ)) + C ∧
        ∑ x ∈ S, (1 : ℚ) / (x : ℚ) = (a : ℚ) / (b : ℚ) := by
  refine ⟨58, by norm_num, ?_⟩
  intro a b ha hab
  classical
  have hex : ∃ n : ℕ, b < voseM (n + 1) := by
    refine ⟨b, ?_⟩
    have h1 : b < 2 ^ (8 * (b + 1) ^ 2) := by
      have hlt : b < 2 ^ b := nat_lt_two_pow b
      exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by nlinarith))
    exact lt_of_lt_of_le h1 (two_pow_eight_sq_le_voseM (b + 1))
  let n : ℕ := Nat.find hex
  have hn_spec : b < voseM (n + 1) := Nat.find_spec hex
  obtain ⟨U, V, hdisj, hcard, hU, hV, hsum⟩ :=
    vose_fraction_tower (K := n + 1) (by omega) ha hab hn_spec
  refine ⟨U ∪ V, ?_, ?_, hsum⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hxU | hxV
    · have := (hU x hxU).1; omega
    · have := (hV x hxV).1; have := voseM_pos (n + 1); omega
  · have hcard_UV : (U ∪ V).card ≤ 40 * n + 58 := by
      rw [Finset.card_union_of_disjoint hdisj]; omega
    have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
    have hlog_b_nonneg : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by linarith)
    by_cases hn0 : n = 0
    · rw [hn0, mul_zero, zero_add] at hcard_UV
      have h1 : ((U ∪ V).card : ℝ) ≤ 58 := by exact_mod_cast hcard_UV
      have h2 : (0 : ℝ) ≤ 58 * Real.sqrt (Real.log (b : ℝ)) := by positivity
      linarith
    · have hn_ge1 : 1 ≤ n := by omega
      have hmin : ¬ b < voseM n := by
        have hlt : n - 1 < n := by omega
        have h := Nat.find_min hex hlt
        have : n - 1 + 1 = n := by omega
        rwa [this] at h
      have h2pow_le_b : 2 ^ (8 * n ^ 2) ≤ b :=
        le_trans (two_pow_eight_sq_le_voseM n) (by omega)
      have h2pow_le_bR : ((2 : ℝ) ^ (8 * n ^ 2)) ≤ (b : ℝ) := by exact_mod_cast h2pow_le_b
      have hlog_ineq : ((8 * n ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (b : ℝ) := by
        have h := Real.log_le_log (by positivity) h2pow_le_bR
        rwa [Real.log_pow] at h
      have hlog2_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
        have he : Real.exp 1 < (4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h1 : (1 : ℝ) < Real.log 4 := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) he
        have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [this, Real.log_pow]; norm_num
        linarith
      have hn_sq_le : (n : ℝ) ^ 2 ≤ Real.log (b : ℝ) := by
        have hcast : ((8 * n ^ 2 : ℕ) : ℝ) = 8 * (n : ℝ) ^ 2 := by push_cast; ring
        rw [hcast] at hlog_ineq
        nlinarith
      have hn_le_sqrt : (n : ℝ) ≤ Real.sqrt (Real.log (b : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ))]
        exact Real.sqrt_le_sqrt hn_sq_le
      have hcardR : ((U ∪ V).card : ℝ) ≤ 40 * (n : ℝ) + 58 := by exact_mod_cast hcard_UV
      have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.log (b : ℝ)) := Real.sqrt_nonneg _
      linarith

private def modThreeRow (m i : ℕ) : Finset ℕ :=
  modThreeUnitySet.image fun d => d * (m + i) * (m + i + 1)

private lemma modThreeRow_props (m i : ℕ) (_hm : 1 ≤ m) :
    (modThreeRow m i).card = 13 ∧
    (∀ w ∈ modThreeRow m i, 3 ∣ w ∧ 3 * m * (m + 1) ≤ w) ∧
    ∑ w ∈ modThreeRow m i, (1 : ℚ) / (w : ℚ) =
      (1 : ℚ) / (((m + i) * (m + i + 1) : ℕ) : ℚ) := by
  have hinj : Function.Injective (fun d : ℕ => d * (m + i) * (m + i + 1)) := by
    intro d₁ d₂ heq
    have hpos : 0 < (m + i) * (m + i + 1) := by positivity
    have heq' : d₁ * ((m + i) * (m + i + 1)) = d₂ * ((m + i) * (m + i + 1)) := by
      linarith
    exact nat_mul_right_cancel hpos heq'
  refine ⟨?_, ?_, ?_⟩
  · unfold modThreeRow
    rw [Finset.card_image_of_injective _ hinj, modThreeUnitySet_card]
  · intro w hw
    unfold modThreeRow at hw
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw
    have hd3 := modThreeUnitySet_dvd_three d hd
    have hdb := (modThreeUnitySet_bounds d hd).1
    refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd3 _) _, ?_⟩
    calc
      3 * m * (m + 1) = 3 * (m * (m + 1)) := by ring
      _ ≤ d * ((m + i) * (m + i + 1)) :=
          Nat.mul_le_mul hdb (Nat.mul_le_mul (by omega) (by omega))
      _ = d * (m + i) * (m + i + 1) := by ring
  · unfold modThreeRow
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    have hterm : ∀ d ∈ modThreeUnitySet,
        (1 : ℚ) / ((d * (m + i) * (m + i + 1) : ℕ) : ℚ) =
          ((1 : ℚ) / (((m + i) * (m + i + 1) : ℕ) : ℚ)) * ((1 : ℚ) / (d : ℚ)) := by
      intro d hd
      have hd_pos : 0 < d := lt_of_lt_of_le (by decide : 0 < 3) (modThreeUnitySet_bounds d hd).1
      have hd0 : (d : ℚ) ≠ 0 := by positivity
      have hm_pos : 0 < (m + i) * (m + i + 1) := by positivity
      have hm0 : (((m + i) * (m + i + 1) : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast at hm0 ⊢
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, modThreeUnitySet_sum, mul_one]

private lemma modThreeRow_disjoint {m i₁ i₂ : ℕ}
    (hm : 433 ≤ m) (hi₁ : i₁ < 3) (hi₂ : i₂ < 3) (hne : i₁ ≠ i₂) :
    Disjoint (modThreeRow m i₁) (modThreeRow m i₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  unfold modThreeRow at hw₁ hw₂
  obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hw₁
  obtain ⟨d₂, hd₂, heq⟩ := Finset.mem_image.mp hw₂
  have hb₁ := (modThreeUnitySet_bounds d₁ hd₁).1
  have hb₂ := (modThreeUnitySet_bounds d₂ hd₂).1
  have hpoly : 9 * ((m + 2) * (m + 3)) < 10 * (m * (m + 1)) := by nlinarith
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · have hrat := modThreeUnitySet_ratio d₂ hd₂ d₁ hd₁ hlt
    have h1 : (m + i₁) * (m + i₁ + 1) ≤ (m + 2) * (m + 3) := by nlinarith
    have h2 : m * (m + 1) ≤ (m + i₂) * (m + i₂ + 1) := by nlinarith
    have hlhs : 10 * (d₁ * (m + i₁) * (m + i₁ + 1)) ≤ 9 * d₂ * ((m + 2) * (m + 3)) := by
      calc 10 * (d₁ * (m + i₁) * (m + i₁ + 1))
          = (10 * d₁) * ((m + i₁) * (m + i₁ + 1)) := by ring
        _ ≤ (9 * d₂) * ((m + 2) * (m + 3)) := Nat.mul_le_mul hrat h1
        _ = 9 * d₂ * ((m + 2) * (m + 3)) := by ring
    have hrhs : 9 * d₂ * ((m + 2) * (m + 3)) < 10 * (d₂ * (m + i₂) * (m + i₂ + 1)) := by
      calc 9 * d₂ * ((m + 2) * (m + 3))
          = d₂ * (9 * ((m + 2) * (m + 3))) := by ring
        _ < d₂ * (10 * (m * (m + 1))) := Nat.mul_lt_mul_of_pos_left hpoly (by omega)
        _ ≤ d₂ * (10 * ((m + i₂) * (m + i₂ + 1))) :=
            Nat.mul_le_mul_left d₂ (Nat.mul_le_mul_left 10 h2)
        _ = 10 * (d₂ * (m + i₂) * (m + i₂ + 1)) := by ring
    omega
  · have hmul_eq : d₁ * ((m + i₁) * (m + i₁ + 1)) = d₁ * ((m + i₂) * (m + i₂ + 1)) := by
      linarith
    have hquad : (m + i₁) * (m + i₁ + 1) = (m + i₂) * (m + i₂ + 1) :=
      nat_mul_left_cancel (by omega) hmul_eq
    rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · have : i₁ + 1 ≤ i₂ := hi; nlinarith
    · exact hne rfl
    · have : i₂ + 1 ≤ i₁ := hi; nlinarith
  · have hrat := modThreeUnitySet_ratio d₁ hd₁ d₂ hd₂ hgt
    have h1 : (m + i₂) * (m + i₂ + 1) ≤ (m + 2) * (m + 3) := by nlinarith
    have h2 : m * (m + 1) ≤ (m + i₁) * (m + i₁ + 1) := by nlinarith
    have hlhs : 10 * (d₂ * (m + i₂) * (m + i₂ + 1)) ≤ 9 * d₁ * ((m + 2) * (m + 3)) := by
      calc 10 * (d₂ * (m + i₂) * (m + i₂ + 1))
          = (10 * d₂) * ((m + i₂) * (m + i₂ + 1)) := by ring
        _ ≤ (9 * d₁) * ((m + 2) * (m + 3)) := Nat.mul_le_mul hrat h1
        _ = 9 * d₁ * ((m + 2) * (m + 3)) := by ring
    have hrhs : 9 * d₁ * ((m + 2) * (m + 3)) < 10 * (d₁ * (m + i₁) * (m + i₁ + 1)) := by
      calc 9 * d₁ * ((m + 2) * (m + 3))
          = d₁ * (9 * ((m + 2) * (m + 3))) := by ring
        _ < d₁ * (10 * (m * (m + 1))) := Nat.mul_lt_mul_of_pos_left hpoly (by omega)
        _ ≤ d₁ * (10 * ((m + i₁) * (m + i₁ + 1))) :=
            Nat.mul_le_mul_left d₁ (Nat.mul_le_mul_left 10 h2)
        _ = 10 * (d₁ * (m + i₁) * (m + i₁ + 1)) := by ring
    omega

private lemma sum_telescoping_shift (m t : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range t,
      ((1 : ℚ) / (((m + i) * (m + i + 1) : ℕ) : ℚ)) =
    (1 : ℚ) / (m : ℚ) - (1 : ℚ) / ((m + t : ℕ) : ℚ) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      have hm0 : (m : ℚ) ≠ 0 := by positivity
      have hmt : (m : ℚ) + (t : ℚ) ≠ 0 := by positivity
      have hmt1 : (m : ℚ) + (t : ℚ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

private lemma modThree_unit_expansion {m : ℕ} (hm : 433 ≤ m) :
    ∃ W : Finset ℕ,
      W.card ≤ 40 ∧
      (∀ w ∈ W, 2 ≤ w ∧ 3 ∣ w) ∧
      ∑ w ∈ W, (1 : ℚ) / (w : ℚ) = (1 : ℚ) / (m : ℚ) := by
  let t : ℕ := 3 - m % 3
  have ht_bounds : 1 ≤ t ∧ t ≤ 3 := by omega
  have ht_dvd : 3 ∣ (m + t) := by
    have : (m + t) % 3 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
  let W_in : Finset ℕ := (Finset.range t).biUnion (modThreeRow m)
  have hpw_disj : (↑(Finset.range t) : Set ℕ).PairwiseDisjoint (modThreeRow m) := by
    intro i₁ hi₁ i₂ hi₂ hne
    have h1 : i₁ < t := Finset.mem_range.mp hi₁
    have h2 : i₂ < t := Finset.mem_range.mp hi₂
    exact modThreeRow_disjoint hm (by omega) (by omega) hne
  have hmt_not_mem : m + t ∉ W_in := by
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨i, _, hw⟩
    have hge := ((modThreeRow_props m i (by omega)).2.1 (m + t) hw).2
    nlinarith
  refine ⟨insert (m + t) W_in, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hmt_not_mem, Finset.card_biUnion hpw_disj]
    have hrow_card : ∀ i ∈ Finset.range t, (modThreeRow m i).card = 13 :=
      fun i _ => (modThreeRow_props m i (by omega)).1
    rw [Finset.sum_congr rfl hrow_card, Finset.sum_const, Finset.card_range, smul_eq_mul]
    linarith [ht_bounds.2]
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwin
    · exact ⟨by omega, ht_dvd⟩
    · rw [Finset.mem_biUnion] at hwin
      rcases hwin with ⟨i, _, hwi⟩
      obtain ⟨hd3, hge⟩ := (modThreeRow_props m i (by omega)).2.1 w hwi
      exact ⟨by nlinarith, hd3⟩
  · rw [Finset.sum_insert hmt_not_mem, Finset.sum_biUnion hpw_disj]
    have hrow_sum : ∀ i ∈ Finset.range t,
        ∑ w ∈ modThreeRow m i, (1 : ℚ) / (w : ℚ) =
          (1 : ℚ) / (((m + i) * (m + i + 1) : ℕ) : ℚ) :=
      fun i _ => (modThreeRow_props m i (by omega)).2.2
    rw [Finset.sum_congr rfl hrow_sum, sum_telescoping_shift m t (by omega)]
    ring

/-- Every `433 ≤ m < voseM K` (`K ≥ 1`) occurs in a `k₀`-term decomposition of `1`
with `3 ≤ k₀ ≤ 40 * K + 58`. -/
theorem occurs_vose_tower {K m : ℕ} (hK : 1 ≤ K) (hm : 433 ≤ m) (hmM : m < voseM K) :
    ∃ k₀ : ℕ, 3 ≤ k₀ ∧ k₀ ≤ 40 * K + 58 ∧ Occurs k₀ m := by
  obtain ⟨U, V, hdisjUV, hcardUV, hU, hV, hsumUV⟩ :=
    vose_fraction_tower hK (a := m - 1) (b := m) (by omega) (by omega) hmM
  have hm_not_V : m ∉ V := by
    intro hmV
    have := (hV m hmV).1
    omega
  have hm_sub_div : ((m - 1 : ℕ) : ℚ) / (m : ℚ) + (1 : ℚ) / (m : ℚ) = 1 := by
    have hm0 : (m : ℚ) ≠ 0 := by positivity
    have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hcast]
    field_simp
    ring
  by_cases hmU : m ∈ U
  · have hm3 : ¬ 3 ∣ m := (hU m hmU).2.2.2
    obtain ⟨W, hW_card, hW_props, hW_sum⟩ := modThree_unit_expansion hm
    have hdisj_UVW : Disjoint (U ∪ V) W := by
      rw [Finset.disjoint_left]
      intro x hxUV hxW
      have hx3 : 3 ∣ x := (hW_props x hxW).2
      rcases Finset.mem_union.mp hxUV with hxU | hxV
      · exact (hU x hxU).2.2.2 hx3
      · exact ((hV x hxV).2 hm3) hx3
    let S : Finset ℕ := (U ∪ V) ∪ W
    have hS_pos : ∀ x ∈ S, 1 ≤ x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxUV | hxW
      · rcases Finset.mem_union.mp hxUV with hxU | hxV
        · have := (hU x hxU).1; omega
        · have := (hV x hxV).1; have := voseM_pos K; omega
      · have := (hW_props x hxW).1; omega
    have hS_sum : ∑ x ∈ S, (1 : ℚ) / (x : ℚ) = 1 := by
      rw [Finset.sum_union hdisj_UVW, hsumUV, hW_sum, hm_sub_div]
    have hmS : m ∈ S := Finset.mem_union_left W (Finset.mem_union_left V hmU)
    have hocc : Occurs S.card m := occurs_of_finset hS_pos hS_sum hmS
    have hS_card_le : S.card ≤ 40 * K + 58 := by
      rw [Finset.card_union_of_disjoint hdisj_UVW, Finset.card_union_of_disjoint hdisjUV]
      omega
    have hS_card_ge2 : 2 ≤ S.card := by
      obtain ⟨w, hwW⟩ : W.Nonempty := by
        apply Finset.card_pos.mp
        by_contra h0
        have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hW0, Finset.sum_empty] at hW_sum
        have : (0 : ℚ) < (1 : ℚ) / (m : ℚ) := by positivity
        linarith
      have hwS : w ∈ S := Finset.mem_union_right (U ∪ V) hwW
      have hne : m ≠ w := by
        intro heq
        subst heq
        exact hm3 (hW_props m hwW).2
      exact Finset.one_lt_card.mpr ⟨m, hmS, w, hwS, hne⟩
    have hdec := decomposition_of_finset hS_pos hS_sum
    have hS_card_ge3 : 3 ≤ S.card := decomposition_length_ge_three hS_card_ge2 hdec
    exact ⟨S.card, hS_card_ge3, hS_card_le, hocc⟩
  · have hm_not_UV : m ∉ U ∪ V := by simp [hmU, hm_not_V]
    let S : Finset ℕ := insert m (U ∪ V)
    have hS_pos : ∀ x ∈ S, 1 ≤ x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxUV
      · omega
      · rcases Finset.mem_union.mp hxUV with hxU | hxV
        · have := (hU x hxU).1; omega
        · have := (hV x hxV).1; have := voseM_pos K; omega
    have hS_sum : ∑ x ∈ S, (1 : ℚ) / (x : ℚ) = 1 := by
      rw [Finset.sum_insert hm_not_UV, hsumUV]
      linarith
    have hmS : m ∈ S := Finset.mem_insert_self m (U ∪ V)
    have hocc : Occurs S.card m := occurs_of_finset hS_pos hS_sum hmS
    have hS_card_le : S.card ≤ 40 * K + 58 := by
      rw [Finset.card_insert_of_notMem hm_not_UV, Finset.card_union_of_disjoint hdisjUV]
      omega
    have hS_card_ge2 : 2 ≤ S.card := by
      have hUV_ne : (U ∪ V).Nonempty := by
        apply Finset.card_pos.mp
        by_contra h0
        have hUV0 : U ∪ V = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hUV0, Finset.sum_empty] at hsumUV
        have : (0 : ℚ) < ((m - 1 : ℕ) : ℚ) / (m : ℚ) := by
          have : 1 ≤ m - 1 := by omega
          positivity
        linarith
      obtain ⟨x, hxUV⟩ := hUV_ne
      have hne : m ≠ x := fun h => hm_not_UV (h ▸ hxUV)
      exact Finset.one_lt_card.mpr ⟨m, hmS, x, Finset.mem_insert_of_mem hxUV, hne⟩
    have hdec := decomposition_of_finset hS_pos hS_sum
    have hS_card_ge3 : 3 ≤ S.card := decomposition_length_ge_three hS_card_ge2 hdec
    exact ⟨S.card, hS_card_ge3, hS_card_le, hocc⟩

/-- Direct lower bound `voseM ((k - 58) / 40) ≤ v(k)` for every `k ≥ 433`. -/
theorem voseM_le_v {k : ℕ} (hk : 433 ≤ k) : voseM ((k - 58) / 40) ≤ v k := by
  set K := (k - 58) / 40
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hK_le : 40 * K + 58 ≤ k := by dsimp only [K]; omega
  have hfirst := v_isFirstMissing (by omega : 1 ≤ k)
  by_contra hlt
  have hv_lt : v k < voseM K := by omega
  have hv_ge2 : 2 ≤ v k := hfirst.1
  by_cases hsmall : v k < 433
  · obtain ⟨k₀, _hk₀3, _hk₀_le, hocc⟩ := every_marker_occurs_bound hv_ge2
    exact hfirst.2.1 (occurs_le_mono (by omega) (by omega : k₀ ≤ k) hocc)
  · obtain ⟨k₀, _hk₀3, hk₀_le, hocc⟩ := occurs_vose_tower hK1 (by omega) hv_lt
    exact hfirst.2.1 (occurs_le_mono (by omega) (le_trans hk₀_le hK_le) hocc)

/-- **van Doorn–Tang Theorem 1.1** (`Math. Proc. Cambridge Philos. Soc.` 181, 2026, `arXiv:2512.22083v2`):
There exists an explicit uniform `c > 0` (`c = log 2 / 200000`) such that `v(k) ≥ exp(c * k^2)`
for all `k ≥ 1` — proved in 100% pure Mathlib with zero `OAI` dependencies. -/
theorem vanDoornTangLowerBound : VanDoornTangLowerBound := by
  let c : ℝ := Real.log 2 / 200000
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, ?_⟩
  intro k hk
  refine ⟨v k, v_isFirstMissing hk, ?_⟩
  by_cases hk433 : 433 ≤ k
  · set K := (k - 58) / 40
    have hK_mul : k ≤ 80 * K := by dsimp only [K]; omega
    have hK_sq : k ^ 2 ≤ 800 * (8 * K ^ 2) := by nlinarith
    have hK_sqR : (k : ℝ) ^ 2 ≤ 800 * ((8 * K ^ 2 : ℕ) : ℝ) := by exact_mod_cast hK_sq
    have hexp_le : c * (k : ℝ) ^ 2 ≤ ((8 * K ^ 2 : ℕ) : ℝ) * Real.log 2 := by
      dsimp only [c]
      nlinarith
    have hM_le_v : voseM K ≤ v k := voseM_le_v hk433
    have h2_le_v : (2 : ℝ) ^ (8 * K ^ 2) ≤ (v k : ℝ) := by
      exact_mod_cast le_trans (two_pow_eight_sq_le_voseM K) hM_le_v
    calc
      Real.exp (c * (k : ℝ) ^ 2)
          ≤ Real.exp (((8 * K ^ 2 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
      _ = (Real.exp (Real.log 2)) ^ (8 * K ^ 2) := by rw [Real.exp_nat_mul]
      _ = (2 : ℝ) ^ (8 * K ^ 2) := by rw [Real.exp_log (by norm_num)]
      _ ≤ (v k : ℝ) := h2_le_v
  · have hkle : (k : ℝ) ≤ 432 := by exact_mod_cast (by omega : k ≤ 432)
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hk2_le : (k : ℝ) ^ 2 ≤ 200000 := by nlinarith
    have hcle : c * (k : ℝ) ^ 2 ≤ Real.log 2 := by
      dsimp only [c]
      nlinarith
    have h2le : (2 : ℝ) ≤ (v k : ℝ) := by exact_mod_cast (v_isFirstMissing hk).1
    calc
      Real.exp (c * (k : ℝ) ^ 2)
          ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hcle
      _ = 2 := Real.exp_log (by norm_num)
      _ ≤ (v k : ℝ) := h2le

/-- Erdős–Graham (1980) super-factorial growth statement: for every `C > 0`,
`v(k) > C * k!` holds for all sufficiently large `k`. -/
def SuperFactorialGrowth : Prop :=
  ∀ C : ℝ, 0 < C → ∃ K₀ : ℕ, 1 ≤ K₀ ∧
    ∀ k : ℕ, K₀ ≤ k → ∃ m : ℕ, IsFirstMissing k m ∧
      C * (Nat.factorial k : ℝ) < (m : ℝ)

private lemma factorial_le_self_pow : ∀ k : ℕ, Nat.factorial k ≤ k ^ k
  | 0 => by decide
  | k + 1 => by
      rw [Nat.factorial_succ]
      calc
        (k + 1) * Nat.factorial k ≤ (k + 1) * k ^ k :=
          Nat.mul_le_mul_left (k + 1) (factorial_le_self_pow k)
        _ ≤ (k + 1) * (k + 1) ^ k :=
          Nat.mul_le_mul_left (k + 1) (Nat.pow_le_pow_left (by omega) k)
        _ = (k + 1) ^ (k + 1) := by rw [← pow_succ']

/-- **Super-Factorial Growth of `v(k)`** (resolving the Erdős–Graham 1980 factorial benchmark):
For every `C > 0`, `C * k! < v(k)` holds for all sufficiently large `k`. -/
theorem superFactorialGrowth : SuperFactorialGrowth := by
  obtain ⟨c, hc_pos, hvdt⟩ := vanDoornTangLowerBound
  intro C _hC
  let C₁ : ℝ := max C 1
  have hC₁_ge1 : 1 ≤ C₁ := le_max_right C 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one hC₁_ge1
  let N₁ : ℕ := Nat.ceil (8 / c ^ 2) + 2
  let N₂ : ℕ := Nat.ceil (2 * (Real.log C₁ + 1) / c) + 2
  refine ⟨max N₁ N₂, by dsimp only [N₁]; omega, ?_⟩
  intro k hk
  have hk1 : 1 ≤ k := by
    have : N₁ ≤ k := le_trans (le_max_left N₁ N₂) hk
    dsimp only [N₁] at this; omega
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  obtain ⟨m, hfirst, hm⟩ := hvdt k hk1
  refine ⟨m, hfirst, ?_⟩
  have hk_N1 : (8 / c ^ 2 : ℝ) ≤ (k : ℝ) := by
    have h1 : N₁ ≤ k := le_trans (le_max_left N₁ N₂) hk
    have h2 : (8 / c ^ 2 : ℝ) ≤ (Nat.ceil (8 / c ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (8 / c ^ 2) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (by dsimp only [N₁] at h1; omega : Nat.ceil (8 / c ^ 2) ≤ k)
    linarith
  have hquad_exp : ((c / 2) * (k : ℝ)) ^ 2 / 2 ≤ Real.exp ((c / 2) * (k : ℝ)) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ (c / 2) * (k : ℝ)) 3
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    nlinarith
  have hk_le_quad : (k : ℝ) ≤ ((c / 2) * (k : ℝ)) ^ 2 / 2 := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have hmul : 8 ≤ c ^ 2 * (k : ℝ) := by
      have := (div_le_iff₀ hc2_pos).mp hk_N1
      linarith
    have : 8 * (k : ℝ) ≤ (c ^ 2 * (k : ℝ)) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hmul hk_posR.le
    linarith
  have hlog_k : Real.log (k : ℝ) ≤ (c / 2) * (k : ℝ) := by
    have hle : (k : ℝ) ≤ Real.exp ((c / 2) * (k : ℝ)) := le_trans hk_le_quad hquad_exp
    have hlog := Real.log_le_log hk_posR hle
    rwa [Real.log_exp] at hlog
  have hk_N2 : 2 * (Real.log C₁ + 1) / c < (k : ℝ) := by
    have h1 : N₂ ≤ k := le_trans (le_max_right N₁ N₂) hk
    have h2 : 2 * (Real.log C₁ + 1) / c ≤ (Nat.ceil (2 * (Real.log C₁ + 1) / c) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil (2 * (Real.log C₁ + 1) / c) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (by dsimp only [N₂] at h1; omega :
        Nat.ceil (2 * (Real.log C₁ + 1) / c) + 1 ≤ k)
    linarith
  have hlog_C1 : Real.log C₁ < (c / 2) * (k : ℝ) ^ 2 := by
    have hmul : 2 * (Real.log C₁ + 1) < (k : ℝ) * c := (div_lt_iff₀ hc_pos).mp hk_N2
    have hkr1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hksq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk_le_sq : c * (k : ℝ) ≤ c * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hksq hc_pos.le
    linarith
  have hfact : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast factorial_le_self_pow k
  have hkpow_eq : (k : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (k : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hk_posR]
  have hsum_lt : Real.log C₁ + (k : ℝ) * Real.log (k : ℝ) < c * (k : ℝ) ^ 2 := by
    have h1 : (k : ℝ) * Real.log (k : ℝ) ≤ (c / 2) * (k : ℝ) ^ 2 := by
      calc (k : ℝ) * Real.log (k : ℝ)
          ≤ (k : ℝ) * ((c / 2) * (k : ℝ)) := mul_le_mul_of_nonneg_left hlog_k hk_posR.le
        _ = (c / 2) * (k : ℝ) ^ 2 := by ring
    linarith
  calc
    C * (Nat.factorial k : ℝ)
        ≤ C₁ * (k : ℝ) ^ k :=
          mul_le_mul (le_max_left C 1) hfact (by positivity) hC₁_pos.le
    _ = Real.exp (Real.log C₁) * Real.exp ((k : ℝ) * Real.log (k : ℝ)) := by
          rw [Real.exp_log hC₁_pos, hkpow_eq]
    _ = Real.exp (Real.log C₁ + (k : ℝ) * Real.log (k : ℝ)) := by rw [← Real.exp_add]
    _ < Real.exp (c * (k : ℝ) ^ 2) := Real.exp_lt_exp.mpr hsum_lt
    _ ≤ (m : ℝ) := hm

/-- Master resolution theorem for Erdős Problem #293 (`JSP-000249`):
combines the uniform quadratic-exponential van Doorn–Tang lower bound (`v(k) ≥ exp(c * k^2)`),
super-factorial growth (`v(k) > C * k!` eventually), and the Curtiss–Sylvester doubly exponential
upper bound (`v(k) ≤ 1 + k ^ (2 ^ (k - 1))`). -/
theorem erdos_293_pure_mathlib_resolution :
    VanDoornTangLowerBound ∧ SuperFactorialGrowth ∧ SylvesterUpperBound :=
  ⟨vanDoornTangLowerBound, superFactorialGrowth, sylvesterUpperBound⟩

end Erdos293
