import Target
import LurothProof.Cover

theorem wishpool_solution : wishpool_target_prop := by
  intro r
  let m : ℤ := 1 - ⌊r⌋
  have hr : r + (m : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by
    have h0 := Int.floor_le r
    have h1 := Int.lt_floor_add_one r
    change 1 ≤ r + (m : ℝ) ∧ r + (m : ℝ) ≤ 2
    simp only [m, Int.cast_sub, Int.cast_one]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨x, y, hxy⟩ := Luroth.interval_in_sum hr
  refine ⟨Luroth.value x, ?_, Luroth.value y, ?_, m, hxy⟩
  · refine ⟨fun n => Luroth.digit (x n), ?_, (Luroth.summable_term x).hasSum⟩
    intro n
    have h := (x n).isLt
    change 2 ≤ (x n).val + 2 ∧ (x n).val + 2 ≤ 3
    omega
  · refine ⟨fun n => Luroth.digit (y n), ?_, (Luroth.summable_term y).hasSum⟩
    intro n
    have h := (y n).isLt
    change 2 ≤ (y n).val + 2 ∧ (y n).val + 2 ≤ 4
    omega
