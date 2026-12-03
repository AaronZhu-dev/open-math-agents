import OMAReductions.R_Erdos273_erdos_273_R1_H2_R1

-- Step Erdos273.erdos_273.R1.H2.R1.H1: hypothesis H1 of reduction Erdos273.erdos_273.R1.H2.R1
-- Credit: @AaronZhu-dev
-- H1 := let C (s : Finset ℕ) := (∀ d ∈ s, 2 ≤ d ∧ (2*d+1).Prime) ∧     ∃ a : ℕ → ℕ, ∀ n : ℕ, ∃ d ∈ s, n ≡ a d [MOD d]   ∃ s t : Finset ℕ, C s ∧ C t ∧ (s ∩ t).card ≤ 8

private theorem extendCover {S : Finset ℕ} {M : ℕ} (hM : 0 < M) (a : ℕ → ℕ)
    (hd : ∀ d ∈ S, d ∣ M) (h : ∀ x : Fin M, ∃ d ∈ S, (x.val % d) = (a d % d)) :
    ∀ n : ℕ, ∃ d ∈ S, n ≡ a d [MOD d] := by
  intro n
  obtain ⟨d, hmem, heq⟩ := h ⟨n % M, Nat.mod_lt _ hM⟩
  refine ⟨d, hmem, ?_⟩
  change n % d = a d % d
  simpa only [Nat.mod_mod_of_dvd n (hd d hmem)] using heq

private def mods1 : Finset ℕ := {2, 3, 5, 6, 9, 15, 18, 20, 30, 36, 90}

private def residue1 : ℕ → ℕ
  | 2 => 0
  | 3 => 0
  | 5 => 3
  | 6 => 1
  | 9 => 2
  | 15 => 11
  | 18 => 17
  | 20 => 7
  | 30 => 29
  | 36 => 5
  | 90 => 5
  | _ => 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem finiteCover1 : ∀ x : Fin 180, ∃ d ∈ mods1, x.val % d = residue1 d % d := by
  decide +kernel

private def mods2 : Finset ℕ := {2, 3, 5, 6, 8, 9, 15, 18, 36, 54, 120, 135, 216, 270}

private def residue2 : ℕ → ℕ
  | 2 => 0
  | 3 => 0
  | 5 => 4
  | 6 => 1
  | 8 => 5
  | 9 => 5
  | 15 => 8
  | 18 => 17
  | 36 => 11
  | 54 => 11
  | 120 => 17
  | 135 => 110
  | 216 => 209
  | 270 => 191
  | _ => 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem finiteCover2 : ∀ x : Fin 1080, ∃ d ∈ mods2, x.val % d = residue2 d % d := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R1.H1 := by
  refine ⟨mods1, mods2, ⟨by decide +kernel, residue1, ?_⟩, ⟨by decide +kernel, residue2, ?_⟩, by decide⟩
  · exact extendCover (M := 180) (by decide) residue1 (by decide) finiteCover1
  · exact extendCover (M := 1080) (by decide) residue2 (by decide) finiteCover2
