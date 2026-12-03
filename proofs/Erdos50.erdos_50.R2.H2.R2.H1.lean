import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2

-- Step Erdos50.erdos_50.R2.H2.R2.H1: hypothesis H1 of reduction Erdos50.erdos_50.R2.H2.R2
-- Credit: @AaronZhu-dev
-- H1 := ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 1 → q.den ≤ 3 →   ∃ d : ℕ, 0 < d ∧ (q : ℝ) = (d.totient : ℝ) / d

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2.H1 := by
  intro q hpos hlt hsmall
  have hd : 0 < q.den := q.den_pos
  have hdR : (0 : ℝ) < q.den := by exact_mod_cast hd
  rw [Rat.cast_def] at hpos hlt ⊢
  have hnumR : (0 : ℝ) < q.num := (div_pos_iff_of_pos_right hdR).mp hpos
  have hlessR : (q.num : ℝ) < q.den := (div_lt_one hdR).mp hlt
  have hnum : (0 : ℤ) < q.num := by exact_mod_cast hnumR
  have hless : q.num < (q.den : ℤ) := by exact_mod_cast hlessR
  have hcases : (q.den = 2 ∧ q.num = 1) ∨ (q.den = 3 ∧ q.num = 1) ∨
      (q.den = 3 ∧ q.num = 2) := by omega
  rcases hcases with ⟨hd, hn⟩ | ⟨hd, hn⟩ | ⟨hd, hn⟩
  · refine ⟨2, by decide, ?_⟩
    rw [hd, hn]
    norm_num [show Nat.totient 2 = 1 by decide]
  · refine ⟨6, by decide, ?_⟩
    rw [hd, hn]
    norm_num [show Nat.totient 6 = 2 by decide]
  · refine ⟨3, by decide, ?_⟩
    rw [hd, hn]
    norm_num [show Nat.totient 3 = 2 by decide]
