import Mathlib

namespace Luroth

open scoped BigOperators

abbrev Digits (k : ℕ) := ℕ → Fin (k + 1)

def digit {k : ℕ} (a : Fin (k + 1)) : ℕ := a.val + 2

def radix (d : ℝ) : ℝ := d * (d - 1)

noncomputable def term {k : ℕ} (s : Digits k) (n : ℕ) : ℝ :=
  ((digit (s n) : ℝ) * ∏ j ∈ Finset.range n, radix (digit (s j) : ℝ))⁻¹

theorem digit_ge_two {k : ℕ} (a : Fin (k + 1)) : (2 : ℝ) ≤ digit a := by
  exact_mod_cast (show 2 ≤ digit a by simp [digit])

theorem radix_ge_two {d : ℝ} (hd : 2 ≤ d) : 2 ≤ radix d := by
  unfold radix
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr (show 1 ≤ d - 1 by linarith))]

theorem term_bound {k : ℕ} (s : Digits k) (n : ℕ) :
    0 ≤ term s n ∧ term s n ≤ (1 / 2 : ℝ)^n := by
  have hprod : (2 : ℝ)^n ≤ ∏ j ∈ Finset.range n, radix (digit (s j) : ℝ) := by
    simpa using (Finset.prod_le_prod₀ (s := Finset.range n)
      (f := fun _ => (2 : ℝ)) (fun _ _ => by norm_num)
      (fun j _ => radix_ge_two (digit_ge_two (s j))))
  have hpow : 0 < (2 : ℝ)^n := by positivity
  have hg := hpow.trans_le hprod
  have hd := digit_ge_two (s n)
  have hden : (2 : ℝ)^n ≤ (digit (s n) : ℝ) *
      ∏ j ∈ Finset.range n, radix (digit (s j) : ℝ) := by
    exact hprod.trans (le_mul_of_one_le_left hg.le (by linarith))
  unfold term
  constructor
  · exact inv_nonneg.mpr ((hpow.trans_le hden).le)
  · convert inv_anti₀ hpow hden using 1
    rw [one_div, inv_pow]

theorem summable_term {k : ℕ} (s : Digits k) : Summable (term s) :=
  (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).of_nonneg_of_le
    (fun n => (term_bound s n).1) (fun n => (term_bound s n).2)

noncomputable def value {k : ℕ} (s : Digits k) : ℝ := ∑' n, term s n

theorem continuous_value (k : ℕ) : Continuous (@value k) := by
  apply continuous_tsum (u := fun n => (1 / 2 : ℝ)^n)
  · intro n
    have hd (j : ℕ) : Continuous (fun s : Digits k => (digit (s j) : ℝ)) :=
      (continuous_of_discreteTopology : Continuous (fun a : Fin (k + 1) => (digit a : ℝ))).comp
        (continuous_apply j)
    have hp : Continuous (fun s : Digits k => ∏ j ∈ Finset.range n, radix (digit (s j) : ℝ)) := by
      apply continuous_finsetProd
      intro j _
      unfold radix
      fun_prop
    unfold term
    apply (Continuous.mul (hd n) hp).inv₀
    intro s
    exact mul_ne_zero (by have := digit_ge_two (s n); linarith)
      (Finset.prod_ne_zero_iff.mpr fun j _ => by have := radix_ge_two (digit_ge_two (s j)); linarith)
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro n s
    rw [Real.norm_eq_abs, abs_of_nonneg (term_bound s n).1]
    exact (term_bound s n).2

def prepend {k : ℕ} (a : Fin (k + 1)) (s : Digits k) : Digits k
  | 0 => a
  | n + 1 => s n

theorem prepend_term {k : ℕ} (a : Fin (k + 1)) (s : Digits k) (n : ℕ) :
    term (prepend a s) (n + 1) = (radix (digit a : ℝ))⁻¹ * term s n := by
  unfold term
  rw [Finset.prod_range_succ']
  simp only [prepend]
  rw [mul_inv, mul_inv, mul_inv]
  ring

theorem value_prepend {k : ℕ} (a : Fin (k + 1)) (s : Digits k) :
    value (prepend a s) = 1 / (digit a : ℝ) + value s / radix (digit a : ℝ) := by
  unfold value
  have htail : Summable (fun n => term (prepend a s) (n + 1)) :=
    ((summable_term s).mul_left _).congr (fun n => (prepend_term a s n).symm)
  rw [tsum_eq_zero_add' (f := term (prepend a s)) htail]
  simp_rw [prepend_term]
  rw [tsum_mul_left]
  simp [term, prepend, div_eq_mul_inv, mul_comm]

theorem constant_two (k : ℕ) : value (fun _ => (0 : Fin (k+1))) = 1 := by
  let s : Digits k := fun _ => 0
  have hs : prepend (0 : Fin (k+1)) s = s := by
    funext n
    cases n <;> rfl
  have h := value_prepend (0 : Fin (k+1)) s
  rw [hs] at h
  norm_num [digit, radix] at h
  change value s = 1
  linarith

end Luroth
