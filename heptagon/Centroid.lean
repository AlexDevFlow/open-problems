import Mathlib
/-! Global control of the finite angular displacement of a centroid. -/
namespace Heptagon
open Real Finset
noncomputable section

theorem sine_cubic {t : ℝ} (ht : 0 ≤ t) : sin t + sin t ^ 3 / 6 ≤ t := by
  let f (x : ℝ) := x - (sin x + sin x ^ 3 / 6)
  have mono : Monotone f := by
    refine monotone_of_deriv_nonneg (by unfold f; fun_prop) ?_
    intro x
    have d : HasDerivAt f (1 - (cos x + 3 * sin x ^ (3-1) * cos x / 6)) x := by
      exact (hasDerivAt_id' x).sub ((hasDerivAt_sin x).add
        (((hasDerivAt_sin x).pow 3).div_const 6))
    rw [d.deriv]
    have h : 0 ≤ (1-cos x)^2 * (2+cos x) :=
      mul_nonneg (sq_nonneg _) (by linarith [neg_one_le_cos x])
    norm_num
    nlinarith only [h, congrArg (fun z : ℝ => z * cos x) (sin_sq_add_cos_sq x)]
  have h := mono ht
  simp [f] at h
  linarith

theorem sine_factor (t : ℝ) : sin t ^ 2 * (1 + sin t ^ 2/3) ≤ t^2 := by
  have hs : |sin t| + |sin t|^3 / 6 ≤ |t| := by
    have hu : arcsin |sin t| ≤ |t| := by
      by_cases small : |t| ≤ π/2
      · have ht := arcsin_sin (abs_le.mp small).1 (abs_le.mp small).2
        rcases le_total 0 (sin t) with hp|hn
        · rw [abs_of_nonneg hp, ht]
          exact le_abs_self t
        · rw [abs_of_nonpos hn, arcsin_neg, ht]
          exact neg_le_abs t
      · exact le_trans (arcsin_le_pi_div_two _) (le_of_not_ge small)
    have h := sine_cubic (arcsin_nonneg.mpr (abs_nonneg (sin t)))
    rw [sin_arcsin (by linarith [abs_nonneg (sin t)]) (abs_sin_le_one _)] at h
    exact h.trans hu
  have h := pow_le_pow_left₀ (by positivity) hs 2
  rw [sq_abs] at h
  rw [← sq_abs (sin t)]
  nlinarith only [h, sq_nonneg (|sin t| ^ 3)]

theorem centroid_point (x d : ℝ) :
    (sin (x+d) - sin x)^2 ≤ d^2 * (cos x^2 + 3/4 * sin x^2) := by
  let t := d/2
  have e : sin (x+d) - sin x = 2*sin t*(cos x*cos t - sin x*sin t) := by
    rw [sin_sub_sin, show (x+d+x)/2 = x+t by unfold t; ring,
        show (x+d-x)/2 = t by unfold t; ring, cos_add]
  have cs : (cos x*cos t - sin x*sin t)^2 ≤
      (1+sin t^2/3)*(cos x^2+3/4*sin x^2) := by
    have h := sq_nonneg (4*cos x*sin t + 3*sin x*cos t)
    have h' := congrArg (fun z : ℝ => z*(cos x^2+3/4*sin x^2)) (sin_sq_add_cos_sq t)
    nlinarith only [h,h']
  have h := mul_le_mul_of_nonneg_left cs (sq_nonneg (sin t))
  have g := mul_le_mul_of_nonneg_right (sine_factor t) (show 0 ≤ cos x^2 + 3/4*sin x^2 by positivity)
  rw [e, show d^2 = 4*t^2 by unfold t; ring]
  linarith only [h,g]

variable {ι : Type*} [Fintype ι]

theorem weighted_cs {m : ι → ℝ} (pos : ∀ i, 0 < m i) (x y : ι → ℝ) :
    (∑ i, m i * (x i * y i))^2 ≤ (∑ i, m i * x i^2) * ∑ i, m i * y i^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ
    (fun i => √(m i) * x i) (fun i => √(m i) * y i)
  have aux (i : ι) : √(m i)*x i*(√(m i)*y i) = m i*(x i*y i) := by
    rw [mul_mul_mul_comm, mul_self_sqrt (pos i).le]
  simp only [aux, mul_pow, sq_sqrt (pos _).le] at h
  exact h

theorem centroid_sum {m θ : ι → ℝ} (pos : ∀ i, 0 < m i)
    (unit : ∑ i, m i = 1) (cy : ∑ i, m i * sin (θ i) = 0)
    (moment : ∑ i, m i * cos (θ i)^2 ≤ 7/12) (d : ι → ℝ) :
    (∑ i, m i * sin (θ i + d i))^2 ≤ (∑ i, m i * d i^2) * (43/48) := by
  let y (i : ι) := (sin (θ i + d i) - sin (θ i)) / d i
  have yp (i : ι) : y i ^ 2 ≤ 3/4 + 1/4 * cos (θ i)^2 := by
    by_cases hz : d i = 0
    · simp [y, hz]; positivity
    unfold y
    rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero hz)]
    have e : 3/4 + 1/4 * cos (θ i)^2 = cos (θ i)^2 + 3/4 * sin (θ i)^2 := by
      linarith [sin_sq_add_cos_sq (θ i)]
    rw [e, mul_comm]
    exact centroid_point _ _
  have ys : (∑ i, m i * y i^2) ≤ 43/48 := by
    have h : (∑ i, m i * y i^2) ≤ ∑ i, (3/4*m i + 1/4*(m i*cos (θ i)^2)) :=
      sum_le_sum fun i _ => by linarith only [mul_le_mul_of_nonneg_left (yp i) (pos i).le]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, unit] at h
    linarith
  have h := weighted_cs pos d y
  have eq (i : ι) : m i * (d i * y i) =
      m i * sin (θ i + d i) - m i * sin (θ i) := by
    by_cases hz : d i = 0
    · simp [hz]
    unfold y
    rw [mul_div_cancel₀ _ hz, mul_sub]
  simp only [eq, sum_sub_distrib, cy, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left ys
    (sum_nonneg fun i _ => mul_nonneg (pos i).le (sq_nonneg _)))

end
end Heptagon
