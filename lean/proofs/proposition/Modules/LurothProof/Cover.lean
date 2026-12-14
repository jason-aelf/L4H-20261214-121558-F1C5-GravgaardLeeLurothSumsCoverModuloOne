import LurothProof.Certificate
import LurothProof.Series

namespace Luroth

open LurothCertificate

private theorem half_bound {d : ℝ} (hd : 2 ≤ d) : 1 / radix d ≤ 1 / 2 := by
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (radix_ge_two hd)

private theorem digit_ofNat {k d : ℕ} (lo : 2 ≤ d) (hi : d ≤ k + 2) :
    ∃ a : Fin (k + 1), digit a = d :=
  ⟨⟨d - 2, by omega⟩, by simp [digit, Nat.sub_add_cancel lo]⟩

/-- The error is measured relative to the sum of the two cylinder scales.
A split on either side reduces this sum by a uniformly positive fraction. -/
theorem approximate (n : ℕ) (i : Index) {z : ℝ} (hz : Inside i z) :
    ∃ x : Digits 1, ∃ y : Digits 2,
      |z - (value x + ratio i * value y)| ≤ (1 + ratio i) * (99 / 100 : ℝ)^n := by
  induction n generalizing i z with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, ?_⟩
    rw [constant_two, constant_two]
    have hz0 := (interval_bounds i).1.trans hz.1
    have hz1 := hz.2.trans (interval_bounds i).2
    rw [mul_one, pow_zero, mul_one, abs_of_nonpos (by linarith)]
    linarith
  | succ n ih =>
    obtain ⟨j, w, hw, step⟩ := next i hz
    obtain ⟨x, y, hxy⟩ := ih j hw
    obtain ⟨hlo, hhi⟩ := ratio_bounds i
    have hi0 : 0 ≤ ratio i := by linarith
    have hn : 0 ≤ (99 / 100 : ℝ)^n := by positivity
    cases step with
    | left d hd hd' hs he =>
      obtain ⟨a, ha⟩ := digit_ofNat (k := 1) hd hd'
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hD : 0 < radix (d : ℝ) := by linarith [radix_ge_two hdR]
      change ratio j = ratio i * radix (d : ℝ) at hs
      change z = 1 / (d : ℝ) + w / radix (d : ℝ) at he
      refine ⟨prepend a x, y, ?_⟩
      rw [value_prepend, ha, he]
      have herr : (1 / (d : ℝ) + w / radix (d : ℝ)) -
          (1 / (d : ℝ) + value x / radix (d : ℝ) + ratio i * value y) =
          (w - (value x + ratio j * value y)) / radix (d : ℝ) := by
        rw [hs]
        field_simp
        ring
      rw [herr, abs_div, abs_of_pos hD]
      have hscale : (1 + ratio j) / radix (d : ℝ) ≤ (1 + ratio i) * (99 / 100) := by
        rw [hs, add_div, mul_div_cancel_right₀ _ hD.ne']
        linarith [half_bound hdR]
      calc
        _ ≤ ((1 + ratio j) * (99 / 100 : ℝ)^n) / radix (d : ℝ) :=
          div_le_div_of_nonneg_right hxy hD.le
        _ = ((1 + ratio j) / radix (d : ℝ)) * (99 / 100 : ℝ)^n := by ring
        _ ≤ ((1 + ratio i) * (99 / 100 : ℝ)) * (99 / 100 : ℝ)^n :=
          mul_le_mul_of_nonneg_right hscale hn
        _ = _ := by rw [pow_succ]; ring
    | right d hd hd' hs he =>
      obtain ⟨a, ha⟩ := digit_ofNat (k := 2) hd hd'
      have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
      change ratio j = ratio i / radix (d : ℝ) at hs
      refine ⟨x, prepend a y, ?_⟩
      rw [value_prepend, ha, he]
      have herr : (ratio i / (d : ℝ) + w) -
          (value x + ratio i * (1 / (d : ℝ) + value y / radix (d : ℝ))) =
          w - (value x + ratio j * value y) := by
        rw [hs]
        ring
      rw [herr]
      have hscale : 1 + ratio j ≤ (1 + ratio i) * (99 / 100) := by
        rw [hs]
        have hHalf := mul_le_mul_of_nonneg_left (half_bound hdR) hi0
        rw [mul_one_div] at hHalf
        linarith
      calc
        _ ≤ (1 + ratio j) * (99 / 100 : ℝ)^n := hxy
        _ ≤ ((1 + ratio i) * (99 / 100 : ℝ)) * (99 / 100 : ℝ)^n :=
          mul_le_mul_of_nonneg_right hscale hn
        _ = _ := by rw [pow_succ]; ring

theorem interval_in_sum {z : ℝ} (hz : z ∈ Set.Icc (1 : ℝ) 2) :
    ∃ x : Digits 1, ∃ y : Digits 2, value x + value y = z := by
  let f (pair : Digits 1 × Digits 2) := value pair.1 + value pair.2
  have hf : Continuous f :=
    ((continuous_value 1).comp continuous_fst).add ((continuous_value 2).comp continuous_snd)
  have hclosed := (isCompact_range hf).isClosed
  have hmem : z ∈ Set.range f := by
    rw [← hclosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (99/100 : ℝ))
      (by norm_num : (99/100 : ℝ) < 1)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
    have hsmall := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
    obtain ⟨x, y, hxy⟩ := approximate N .i0 (root_inside hz)
    change |z - (value x + 1 * value y)| ≤ (1 + 1) * (99 / 100 : ℝ)^N at hxy
    refine ⟨f (x,y), ⟨(x,y), rfl⟩, ?_⟩
    rw [Real.dist_eq]
    dsimp [f]
    rw [one_mul] at hxy
    linarith
  obtain ⟨⟨x,y⟩, hxy⟩ := hmem
  exact ⟨x, y, hxy⟩

end Luroth
