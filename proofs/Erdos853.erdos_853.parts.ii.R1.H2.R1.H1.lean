import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1_H2_R1

-- Step Erdos853.erdos_853.parts.ii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos853.erdos_853.parts.ii.R1.H2.R1
-- Credit: @AaronZhu-dev
-- H1 := (∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →     let g := primeGap (n + 1)     0 < g → g % 2 = 0 →       (∀ i ≤ n, primeGap i ≠ g) →       (∀ t < g, 0 < t → t % 2 = 0 → ∃ i ≤ n, primeGap i = t) →       M * (Nat.log 2 n + 1) ≤ g) →   (     ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,       let g := primeGap (n + 1)       0 < g → g % 2 = 0 →         (∀ i ≤ n, primeGap i ≠ g) →         (∀ t < g, 0 < t → t % 2 = 0 → ∃ i ≤ n, primeGap i = t) →         C * Real.log n ≤ g   )

theorem OMA.solution : OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1.H1 := by
  intro h C
  obtain ⟨M, hM⟩ := exists_nat_ge C
  obtain ⟨N, hN⟩ := h M
  refine Filter.eventually_atTop.2 ⟨max N 1, ?_⟩
  intro n hn g hg heven hfresh hprev
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlen : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < n) hlen
  rw [Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  have hlog' : Real.log (n : ℝ) ≤ (Nat.log 2 n + 1 : ℕ) := by
    exact hlog.trans ((mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg _)).trans_eq (mul_one _))
  have hgap := hN n ((le_max_left N 1).trans hn) hg heven hfresh hprev
  calc
    C * Real.log n ≤ (M : ℝ) * Real.log n :=
      mul_le_mul_of_nonneg_right hM (Real.log_nonneg hnR)
    _ ≤ (M : ℝ) * (Nat.log 2 n + 1 : ℕ) :=
      mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg _)
    _ ≤ _ := by exact_mod_cast hgap
