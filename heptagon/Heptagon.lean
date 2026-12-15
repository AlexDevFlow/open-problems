import Mathlib

/- Mass.lean -/

/-! The two kernel lower bounds and the weighted mass comparison in Section 5. -/
namespace Heptagon
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem low_kernel {r : ℝ} (hr : 0 < r) :
    5/8 ≤ 1/r + r^2/16 - 1/8 := by
  rw [← sub_nonneg]
  have h : 0 ≤ (r - 2)^2 * (r + 4) := by positivity
  apply nonneg_of_mul_nonneg_right _ hr
  field_simp
  nlinarith

theorem high_kernel {r : ℝ} (hr : 0 < r) :
    3293/5000 < 1/r + r^2/12 - 1/6 := by
  let a : ℝ := 91/50
  have ha : 0 < a := by norm_num [a]
  have h₁ : 2/a - r/a^2 ≤ 1/r := by
    field_simp
    nlinarith [sq_nonneg (a-r)]
  have h₂ : r/a^2 - 3/a^4 ≤ r^2/12 := by
    field_simp
    nlinarith [sq_nonneg (a^2*r-6)]
  have h₃ : 3293/5000 < 2/a - 3/a^4 - 1/6 := by norm_num [a]
  linarith

def cost (A : ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * p j * A i j

theorem max_mass {A : ι → ι → ℝ} {m p : ι → ℝ} {L : ℝ}
    (sym : ∀ i j, A i j = A j i)
    (pos : ∀ i, 0 < m i)
    (unit : ∑ i, p i = 1)
    (total : ∑ i, m i = 1)
    (row : ∀ i, ∑ j, m j * A i j = L)
    (off : ∀ i j, i ≠ j → L < A i j) :
    cost A p ≤ L ∧ (L ≤ cost A p → p = m) := by
  classical
  let x (i : ι) := p i / m i
  have hx (i : ι) : m i * x i = p i := mul_div_cancel₀ _ (pos i).ne'
  let W (i j : ι) := m i * m j * (A i j - L)
  have ws (i j : ι) : W i j = W j i := by
    unfold W
    rw [sym i j, mul_comm (m i) (m j)]
  have wr (i : ι) : ∑ j, W i j = 0 := by
    unfold W
    simp_rw [mul_assoc, mul_sub, sum_sub_distrib, ← mul_sum, ← sum_mul, row, total]
    ring
  have diag : ∑ i, ∑ j, W i j * x i ^ 2 = 0 := by
    simp_rw [← sum_mul, wr, zero_mul, sum_const_zero]
  have diag' : ∑ i, ∑ j, W i j * x j ^ 2 = 0 := by
    rw [sum_comm]
    simpa only [show ∀ i j, W j i = W i j from fun i j => ws j i] using diag
  have cross : ∑ i, ∑ j, W i j * (x i * x j) = cost A p - L := by
    have e (i j : ι) : W i j * (x i * x j) =
        p i * p j * A i j - p i * p j * L := by
      unfold W
      rw [← hx i, ← hx j]
      ring
    simp_rw [e, sum_sub_distrib]
    unfold cost
    simp only [← sum_mul, ← mul_sum, unit, one_mul]
  let T (i j : ι) := W i j * (x i - x j)^2
  have tn (i j : ι) : 0 ≤ T i j := by
    by_cases h : i = j
    · simp [T, h]
    · exact mul_nonneg (mul_nonneg (mul_pos (pos i) (pos j)).le (sub_pos.mpr (off i j h)).le)
        (sq_nonneg _)
  have tid : ∑ i, ∑ j, T i j = 2 * (L - cost A p) := by
    have e (i j : ι) : T i j = W i j * x i ^ 2 + W i j * x j ^ 2 -
        2 * (W i j * (x i * x j)) := by unfold T; ring
    simp_rw [e, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [diag, diag', cross]
    ring
  have tpos : 0 ≤ ∑ i, ∑ j, T i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => tn i j
  constructor
  · linarith
  intro h
  have z : ∑ i, ∑ j, T i j = 0 := by linarith
  have same (i j : ι) : x i = x j := by
    by_cases eq : i = j
    · rw [eq]
    have t : T i j = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun k _ => tn i k)).mp
        ((sum_eq_zero_iff_of_nonneg (fun k _ => sum_nonneg fun l _ => tn k l)).mp
          z i (mem_univ i)) j (mem_univ j)
    have w : 0 < W i j := mul_pos (mul_pos (pos i) (pos j)) (sub_pos.mpr (off i j eq))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp t).resolve_left w.ne'))
  funext i
  have xi : x i = 1 := by
    calc
      x i = ∑ j, m j * x i := by rw [← sum_mul, total, one_mul]
      _ = ∑ j, p j := sum_congr rfl fun j _ => by rw [same i j, hx]
      _ = 1 := unit
  rw [← hx i, xi, mul_one]

end
end Heptagon

/- Moment.lean -/
/-! Second moment from the radial and tangential equations. -/
namespace Heptagon
open Finset Real
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem sym_average {m : ι → ℝ} (pos : ∀ i, 0 < m i) (unit : ∑ i, m i = 1)
    (F : ι → ι → ℝ) (b : ℝ) (h : ∀ i j, F i j + F j i ≤ 2*b) :
    (∑ i, m i * ∑ j, m j * F i j) ≤ b := by
  let G (i j : ι) := m i * (m j * F i j)
  have sw : (∑ i, ∑ j, G j i) = ∑ i, ∑ j, G i j := by rw [sum_comm]
  have aux : ∀ i j, G i j + G j i ≤ m i * (m j * (2*b)) := by
    intro i j
    unfold G
    linarith only [mul_le_mul_of_nonneg_left (h i j) (mul_pos (pos i) (pos j)).le]
  have u : (∑ i, ∑ j, (G i j + G j i)) ≤ ∑ i, ∑ j, m i * (m j * (2*b)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => aux i j
  simp only [sum_add_distrib, sw, ← mul_sum, ← sum_mul, unit, one_mul] at u
  simp only [mul_sum]
  unfold G at u
  linarith

def term (x y r : ℝ) : ℝ :=
  5/4 * cos (x+y) + (4*(1/r)-1)*cos (2*x) + 4*(sin (y-x)/r^3)*sin (2*x)

theorem term_pair {x y r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hc : r^2 = 2-2*cos (x-y)) :
    term x y r + term y x r ≤ 2*(1/4) := by
  have two : cos (2*x) + cos (2*y) = 2*cos (x-y)*cos (x+y) := by
    have e := cos_add_cos (2*x) (2*y)
    rw [show (2*x + 2*y)/2 = x+y by ring, show (2*x - 2*y)/2 = x-y by ring] at e
    linarith
  have dif : sin (2*x) - sin (2*y) = 2*cos (x+y)*sin (x-y) := by
    have e := sin_sub_sin (2*x) (2*y)
    rw [show (2*x + 2*y)/2 = x+y by ring, show (2*x - 2*y)/2 = x-y by ring] at e
    linarith
  have skew : sin (y-x) = -sin (x-y) := by rw [← sin_neg, neg_sub]
  have aux : 4*(sin (y-x)/r^3)*(sin (2*x) - sin (2*y)) =
      -4*(1/r)*(1+cos (x-y))*cos (x+y) := by
    by_cases hz : r = 0
    · simp [hz]
    rw [dif, skew]
    have h : 2*sin (x-y)^2 = r^2*(1+cos (x-y)) := by
      rw [hc]
      nlinarith only [sin_sq_add_cos_sq (x-y)]
    field_simp
    linarith only [congrArg (fun z : ℝ => z * cos (x+y)) h]
  have id : term x y r + term y x r =
      2*(5/4 - cos (x-y) - r)*cos (x+y) := by
    have hrinv : (1/r)*(2-2*cos (x-y)) = r := by
      rw [← hc]
      by_cases hz : r = 0
      · simp [hz]
      field_simp
    unfold term
    rw [add_comm y x, skew]
    rw [skew] at aux
    linear_combination (4*(1/r)-1)*two + aux - 2*cos (x+y)*hrinv
  rw [id]
  have h₁ : -(1/4) ≤ (5/4 - cos (x-y) - r) := by nlinarith [sq_nonneg (r-1)]
  have h₂ : (5/4 - cos (x-y) - r) ≤ 1/4 := by nlinarith
  have h₃ := abs_le.mpr (And.intro h₁ h₂)
  have h₄ := mul_le_mul h₃ (abs_cos_le_one (x+y)) (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₄
  linarith [(le_abs_self ((5/4 - cos (x-y) - r)*cos (x+y)))]

theorem moment_cos {m θ : ι → ℝ} {r : ι → ι → ℝ} {L : ℝ}
    (pos : ∀ i, 0 < m i) (unit : ∑ i, m i = 1)
    (sym : ∀ i j, r i j = r j i)
    (rp : ∀ i j, 0 ≤ r i j) (rb : ∀ i j, r i j ≤ 2)
    (chord : ∀ i j, r i j ^ 2 = 2 - 2*cos (θ i - θ j))
    (cx : ∑ i, m i * cos (θ i) = 0) (cy : ∑ i, m i * sin (θ i) = 0)
    (row : ∀ i, ∑ j, m j * (1/r i j) = L)
    (tan : ∀ i, ∑ j, m j * (sin (θ j - θ i)/r i j^3) = 0)
    (large : 5/8 ≤ L) :
    ∑ i, m i * cos (θ i)^2 ≤ 7/12 := by
  let F (i j : ι) := term (θ i) (θ j) (r i j)
  have avg := sym_average pos unit F (1/4) (by
    intro i j
    unfold F
    rw [← sym i j]
    exact term_pair (rp i j) (rb i j) (chord i j))
  have fe (i : ι) : ∑ j, m j * F i j = (4*L-1)*cos (2*θ i) := by
    have e (j : ι) : m j * F i j =
        (5/4*cos (θ i))*(m j*cos (θ j)) - (5/4*sin (θ i))*(m j*sin (θ j)) +
        (4*cos (2*θ i))*(m j*(1/r i j)) - cos (2*θ i)*m j +
        (4*sin (2*θ i))*(m j*(sin (θ j-θ i)/r i j^3)) := by
      unfold F term
      rw [cos_add]
      ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, cx, cy, row, unit, tan]
    ring
  have main : (4*L-1)*(2*(∑ i, m i * cos (θ i)^2)-1) ≤ 1/4 := by
    have e (i : ι) : m i * ((4*L-1)*cos (2*θ i)) =
        (4*L-1)*(2*(m i * cos (θ i)^2) - m i) := by rw [cos_two_mul]; ring
    simp_rw [fe, e, ← mul_sum, sum_sub_distrib, ← mul_sum, unit] at avg
    exact avg
  by_contra! h
  nlinarith

end
end Heptagon

/- Centroid.lean -/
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

/- Curve.lean -/
/-! Secant as a convex function of squared distance from zero. -/
namespace Heptagon
open Real Set
noncomputable section

def slopeK (x : ℝ) : ℝ := if x = 0 then 1 else sin x / (x*cos x^2)

def polyK (v : ℝ) : ℝ := 1 + 5/6*v + 2/3*v^2

private lemma poly_aux {x : ℝ} (hx : 0 ≤ x) (hb : x < π/2) :
    sin x ≥ x * ((1-sin x^2) * polyK (sin x^2)) := by
  let P (v : ℝ) := (1-v) * polyK v
  let F (z : ℝ) := sin z - z * P (sin z^2)
  have pd (v : ℝ) : HasDerivAt P (-(1/6 + v/3 + 2*v^2)) v := by
    unfold P polyK
    convert! ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v)).mul
      (((hasDerivAt_const v (1 : ℝ)).add ((hasDerivAt_id' v).const_mul (5/6))).add
        (((hasDerivAt_id' v).pow 2).const_mul (2/3))) using 1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
    ring
  have der (z : ℝ) : HasDerivAt F (cos z - (P (sin z^2) -
      z * (1/6 + sin z^2/3 + 2*(sin z^2)^2) * (2*sin z*cos z))) z := by
    unfold F
    convert! (hasDerivAt_sin z).sub ((hasDerivAt_id' z).mul
      ((pd (sin z ^ 2)).comp z ((hasDerivAt_sin z).pow 2))) using 1
    simp only [Function.comp_apply, Pi.pow_apply]
    ring
  have nn (z : ℝ) (hz : z ∈ Ioo 0 x) : 0 ≤ deriv F z := by
    rw [(der z).deriv]
    have hc : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [hz.1, pi_pos], hz.2.trans hb⟩
    have hs : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hz.1.le (by linarith [hz.2,pi_pos])
    have cs : cos z ≤ 1 - sin z^2/2 := by
      nlinarith [sin_sq_add_cos_sq z, sq_nonneg (1 - cos z)]
    have q : 0 ≤ polyK (sin z^2) := by unfold polyK; positivity
    have h₁ := mul_le_mul_of_nonneg_right cs q
    have h₂ := mul_le_mul_of_nonneg_right (sin_le hz.1.le)
      (show 0 ≤ (1/6 + sin z^2/3 + 2*(sin z^2)^2) * (2*sin z) by positivity)
    have h₃ : 0 ≤ 1 - cos z * polyK (sin z^2) +
        z * (1/6 + sin z^2/3 + 2*(sin z^2)^2) * (2*sin z) := by
      unfold polyK at *
      linarith only [h₁, h₂, show 0 ≤ sin z^4 by positivity, show 0 ≤ sin z^6 by positivity]
    unfold P
    have he : 1 - sin z^2 = cos z^2 := by linarith [sin_sq_add_cos_sq z]
    rw [he]
    linarith only [mul_nonneg hc.le h₃]
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (show ContinuousOn F (Icc 0 x) from fun z _ => (der z).continuousAt.continuousWithinAt)
    (fun z _ => (der z).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; exact fun z hz => nn z hz)
  have h := mono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  simpa [F,P] using h

theorem poly_lower {x : ℝ} (hx : 0 ≤ x) (hb : x < π/2) :
    polyK (sin x^2) ≤ slopeK x := by
  rcases hx.eq_or_lt with rfl|hp
  · norm_num [slopeK,polyK]
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hb⟩
  rw [slopeK, if_neg hp.ne', le_div_iff₀ (by positivity)]
  have h := poly_aux hp.le hb
  rw [show 1 - sin x^2 = cos x^2 by linarith [sin_sq_add_cos_sq x]] at h
  linarith

theorem slope_mono {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) (hy : y < π/2) :
    slopeK x ≤ slopeK y := by
  rcases hx.eq_or_lt with rfl|xp
  · have h := poly_lower xy hy
    simp [slopeK] at ⊢
    rw [slopeK] at h
    exact le_trans (by unfold polyK; nlinarith [sq_nonneg (sin y),sq_nonneg (sin y^2)]) h
  let f (z : ℝ) := sin z / (z*cos z^2)
  have dp (z : ℝ) (hz : z ∈ Icc x y) : 0 < z*cos z^2 := by
    have hp := xp.trans_le hz.1
    have hc : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hz.2.trans_lt hy⟩
    positivity
  have der (z : ℝ) (hz : z ∈ Icc x y) : HasDerivAt f
      ((cos z * (z*cos z^2) - sin z * (1*cos z^2 + z*(2*cos z^(2-1)* -sin z))) /
       (z*cos z^2)^2) z :=
    (hasDerivAt_sin z).div ((hasDerivAt_id' z).mul ((hasDerivAt_cos z).pow 2)) (dp z hz).ne'
  have nn (z : ℝ) (hz : z ∈ Icc x y) : 0 ≤ deriv f z := by
    have hp := xp.trans_le hz.1
    have hc : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hz.2.trans_lt hy⟩
    have h : 0 ≤ z*(1+sin z^2)-sin z*cos z := by
      have hh := mul_le_mul_of_nonneg_right (sin_le hp.le) hc.le
      nlinarith [cos_le_one z, mul_nonneg hp.le (sq_nonneg (sin z))]
    rw [(der z hz).deriv]
    apply div_nonneg _ (sq_nonneg _)
    norm_num
    linarith only [mul_nonneg hc.le h,
      congrArg (fun a : ℝ => a*z*cos z) (sin_sq_add_cos_sq z)]
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (show ContinuousOn f (Icc x y) from fun z hz => (der z hz).continuousAt.continuousWithinAt)
    (fun z hz => (der z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => nn z (interior_subset hz))
  rw [slopeK, slopeK, if_neg xp.ne', if_neg (xp.trans_le xy).ne']
  exact mono (left_mem_Icc.mpr xy) (right_mem_Icc.mpr xy) xy

private theorem sec_intermediate {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < π/2) :
    ∃ c ∈ Ioo x y, (y^2 - x^2)*slopeK c = 2*(1/cos y - 1/cos x) := by
  have hc (z : ℝ) (hz : z ∈ Icc x y) : 0 < cos z :=
    cos_pos_of_mem_Ioo ⟨by linarith [hz.1,pi_pos], hz.2.trans_lt hy⟩
  have hd (z : ℝ) (hz : z ∈ Icc x y) :
      HasDerivAt (fun t => 1/cos t) (sin z / cos z^2) z := by
    convert! (hasDerivAt_const z (1 : ℝ)).div (hasDerivAt_cos z) (hc z hz).ne' using 1
    ring
  obtain ⟨c,cm,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun z => 1/cos z) (fun z => sin z/cos z^2) hxy
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
    (fun z => z^2) (fun z => 2*z) (by fun_prop)
    (fun z _ => by convert! (hasDerivAt_id' z).pow 2 using 1; norm_num)
  have cp := hx.trans_lt cm.1
  refine ⟨c,cm,?_⟩
  rw [slopeK,if_neg cp.ne',show sin c/(c*cos c^2) = (sin c/cos c^2)/c by ring,
      ← mul_div_assoc, eq]
  field_simp

theorem sec_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (xb : x < π/2) (yb : y < π/2) :
    (y^2 - x^2)*slopeK x ≤ 2*(1/cos y - 1/cos x) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨c,cm,e⟩ := sec_intermediate hx h yb
    rw [← e]
    exact mul_le_mul_of_nonneg_left (slope_mono hx cm.1.le (cm.2.trans yb)) (by nlinarith)
  · simp [h]
  · obtain ⟨c,cm,e⟩ := sec_intermediate hy h xb
    have d := slope_mono (hy.trans cm.1.le) cm.2.le xb
    linarith only [e,mul_le_mul_of_nonneg_left d (show 0 ≤ x^2-y^2 by nlinarith)]

theorem sec_remainder {x y : ℝ} (xb : |x| < π/2) (yb : |y| < π/2) :
    polyK (sin x^2)*(y-x)^2 ≤
      2*(1/cos y-1/cos x) - 2*(sin x/cos x^2)*(y-x) := by
  have h := sec_tangent (abs_nonneg x) (abs_nonneg y) xb yb
  rw [sq_abs, sq_abs, cos_abs, cos_abs] at h
  have e : x*slopeK |x| = sin x / cos x^2 := by
    rcases lt_trichotomy x 0 with hx|hx|hx
    · rw [abs_of_neg hx, slopeK, if_neg (neg_pos.mpr hx).ne', sin_neg, cos_neg]
      have hn := hx.ne
      field_simp [hn]
    · simp [hx]
    · rw [abs_of_pos hx, slopeK, if_neg hx.ne']
      field_simp
  have p := poly_lower (abs_nonneg x) xb
  have hs : sin |x| ^ 2 = sin x^2 := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,sin_neg,neg_sq]
  rw [hs] at p
  rw [← e]
  linarith only [h, mul_le_mul_of_nonneg_right p (sq_nonneg (y-x))]

end
end Heptagon

/- Angular.lean -/
namespace Heptagon
open Real
noncomputable section

def chord (t : ℝ) : ℝ := 2*sin (|t|/2)
def pull (t : ℝ) : ℝ := sin t / chord t ^ 3

theorem chord_neg (t : ℝ) : chord (-t) = chord t := by simp [chord]
theorem pull_neg (t : ℝ) : pull (-t) = -pull t := by simp [pull,chord_neg,neg_div]

theorem chord_sq (t : ℝ) : chord t ^ 2 = 2-2*cos t := by
  have h := cos_two_mul (|t|/2)
  rw [show 2*(|t|/2) = |t| by ring, cos_abs] at h
  unfold chord
  nlinarith only [h, sin_sq_add_cos_sq (|t|/2)]

theorem chord_pos {t : ℝ} (ht : t ≠ 0) (hb : |t| < 2*π) : 0 < chord t :=
  mul_pos (by norm_num) (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith))

theorem chord_le (t : ℝ) : chord t ≤ 2 := by
  unfold chord
  linarith [sin_le_one (|t|/2)]

private theorem angle_pos {t w : ℝ} (ht : 0 < t) (tw : t < 2*π)
    (hw : 0 < w) (ww : w < 2*π) :
    polyK ((1+cos t)/2)*(w-t)^2/16 ≤
      1/chord w - 1/chord t + pull t*(w-t) := by
  let x := t/2-π/2
  let y := w/2-π/2
  have h := sec_remainder (x:=x) (y:=y)
    (by unfold x; rw [abs_lt]; constructor <;> linarith)
    (by unfold y; rw [abs_lt]; constructor <;> linarith)
  have ex : cos x = sin (t/2) := by simp [x, cos_sub]
  have ey : cos y = sin (w/2) := by simp [y, cos_sub]
  have es : sin x = -cos (t/2) := by simp [x, sin_sub]
  have hc : sin x^2 = (1+cos t)/2 := by
    have e := cos_two_mul (t/2)
    rw [show 2*(t/2) = t by ring] at e
    rw [es]
    linarith
  have hp : pull t = -(sin x/cos x^2)/4 := by
    have e := sin_two_mul (t/2)
    rw [show 2*(t/2) = t by ring] at e
    have hpos := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith) (by linarith)
    rw [pull,chord,abs_of_pos ht,e,ex,es]
    field_simp
    ring
  rw [hc,show y-x=(w-t)/2 by unfold y x; ring] at h
  rw [hp, chord, chord, abs_of_pos hw, abs_of_pos ht, ← ex, ← ey]
  have e (a : ℝ) : 1/(2*a) = (1/a)/2 := by rw [div_div, mul_comm]
  rw [e,e]
  linarith only [h]

theorem angle_pair {t w : ℝ}
    (order : (0 < t ∧ t < 2*π ∧ 0 < w ∧ w < 2*π) ∨
      (0 < -t ∧ -t < 2*π ∧ 0 < -w ∧ -w < 2*π) ∨ (t=0 ∧ w=0)) :
    polyK ((1+cos t)/2)*(w-t)^2/16 ≤
      1/chord w - 1/chord t + pull t*(w-t) := by
  rcases order with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨rfl,rfl⟩
  · exact angle_pos a b c d
  · have h := angle_pos a b c d
    rw [cos_neg, chord_neg, chord_neg, pull_neg] at h
    linarith only [h]
  · simp

theorem poly_support (t : ℝ) :
    1039/864 + (5/9)*(cos t+7/12) ≤ polyK ((1+cos t)/2) := by
  unfold polyK
  nlinarith only [sq_nonneg (cos t + 7/12)]

end
end Heptagon

/- Energy.lean -/
namespace Heptagon
open Real Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

def potential (θ : ι → ℝ) (i j : ι) := 1/chord (θ j - θ i)
def kin (θ : ι → ℝ) (i j : ι) := cos (θ j - θ i)
def projX (m θ d : ι → ℝ) := ∑ i, m i * (d i * cos (θ i))
def projY (m θ d : ι → ℝ) := ∑ i, m i * (d i * sin (θ i))
def variance (m d : ι → ℝ) := ∑ i, m i * d i^2

theorem kin_row (m θ d : ι → ℝ) (i : ι) :
    ∑ j, m j * (d j * kin θ i j) =
    cos (θ i)*projX m θ d + sin (θ i)*projY m θ d := by
  unfold kin projX projY
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [cos_sub]
  ring

theorem kin_cost (m θ : ι → ℝ) :
    cost (kin θ) m = (∑ i, m i * cos (θ i))^2 + (∑ i, m i * sin (θ i))^2 := by
  unfold cost kin
  simp only [sq, sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [cos_sub]
  ring

def follows (θ φ : ι → ℝ) : Prop :=
  ∀ i j, (0 < θ j - θ i ∧ θ j - θ i < 2*π ∧ 0 < φ j - φ i ∧ φ j - φ i < 2*π) ∨
    (0 < -(θ j - θ i) ∧ -(θ j - θ i) < 2*π ∧
     0 < -(φ j - φ i) ∧ -(φ j - φ i) < 2*π) ∨ (θ j - θ i = 0 ∧ φ j - φ i = 0)

set_option maxHeartbeats 1600000 in
theorem energy_sum {m θ φ d : ι → ℝ} {a b L : ℝ}
    (pos : ∀ i, 0 < m i) (unit : ∑ i, m i = 1)
    (cx : ∑ i, m i * cos (θ i) = 0) (cy : ∑ i, m i * sin (θ i) = 0)
    (row : ∀ i, ∑ j, m j * potential θ i j = L)
    (tan : ∀ i, ∑ j, m j * pull (θ j - θ i) = 0)
    (order : follows θ φ)
    (diff : ∀ i j, φ j - φ i - (θ j - θ i) = d j - d i)
    (zero : ∑ i, m i * d i = 0)
    (supp : ∀ t : ℝ, a + b * cos t ≤ polyK ((1+cos t)/2)) :
    L + a/8*variance m d - b/8*(projX m θ d ^ 2 + projY m θ d ^ 2)
      ≤ cost (potential φ) m := by
  let F (i j : ι) := potential θ i j - potential φ i j +
      2*d i*pull (θ j-θ i) + (a + b*kin θ i j)/8 * (d i^2 - d i*d j)
  have fpair (i j : ι) : F i j + F j i ≤ 2*0 := by
    have h := angle_pair (order i j)
    rw [diff] at h
    have p := mul_le_mul_of_nonneg_right (supp (θ j-θ i)) (sq_nonneg (d j-d i))
    unfold F potential kin
    rw [show θ i - θ j = -(θ j-θ i) by ring, show φ i - φ j = -(φ j-φ i) by ring,
      chord_neg, chord_neg, pull_neg, cos_neg]
    linarith only [h,p]
  have avg := sym_average pos unit F 0 fpair
  have cr (i : ι) : ∑ j, m j * kin θ i j = 0 := by
    have e := kin_row m θ (fun _ => 1) i
    simpa [projX, projY, cx, cy] using e
  have fr (i : ι) : ∑ j, m j * F i j = L - (∑ j, m j * potential φ i j) +
      a/8*d i^2 - b/8*(d i*cos (θ i)*projX m θ d + d i*sin (θ i)*projY m θ d) := by
    have e (j : ι) : m j * F i j =
        m j * potential θ i j - m j * potential φ i j +
        (2*d i)*(m j * pull (θ j-θ i)) + (a/8*d i^2)*m j -
        (a/8*d i)*(m j*d j) + (b/8*d i^2)*(m j*kin θ i j) -
        (b/8*d i)*(m j*(d j*kin θ i j)) := by unfold F; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, row, tan,
      zero, unit, cr, kin_row]
    ring
  have fe (i : ι) : m i * (∑ j, m j * F i j) =
      L*m i - (∑ j, m i * m j * potential φ i j) + a/8*(m i*d i^2) -
      b/8*(projX m θ d * (m i*(d i*cos (θ i))) + projY m θ d * (m i*(d i*sin (θ i)))) := by
    rw [fr]
    have h : (∑ j, m i * m j * potential φ i j) =
        m i * ∑ j, m j * potential φ i j := by simp only [mul_sum,mul_assoc]
    rw [h]
    ring
  simp only [fe, sum_sub_distrib, sum_add_distrib, ← mul_sum, unit] at avg
  unfold cost variance projX projY
  unfold projX projY at avg
  linarith only [avg]

end
end Heptagon

/- Rotation.lean -/
namespace Heptagon
open Real Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem rotate_y (x y : ℝ) :
    ∃ t : ℝ, (x*sin t + y*cos t)^2 = x^2 + y^2 := by
  let z : ℂ := ⟨y,x⟩
  have hx : ‖z‖ * sin z.arg = x := Complex.norm_mul_sin_arg z
  have hy : ‖z‖ * cos z.arg = y := Complex.norm_mul_cos_arg z
  use z.arg
  rw [← hx, ← hy]
  have h := sin_sq_add_cos_sq z.arg
  linear_combination (‖z‖^2 * (sin z.arg^2 + cos z.arg^2)) * h

theorem rotate_x (x y : ℝ) :
    ∃ t : ℝ, (x*cos t - y*sin t)^2 = x^2 + y^2 := by
  obtain ⟨t,h⟩ := rotate_y (-y) x
  exact ⟨t,by linarith⟩

theorem rot_c (m θ : ι → ℝ) (t : ℝ) :
    ∑ i, m i*cos (θ i+t) = (∑ i, m i*cos (θ i))*cos t - (∑ i, m i*sin (θ i))*sin t := by
  simp only [sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [cos_add]; ring

theorem rot_s (m θ : ι → ℝ) (t : ℝ) :
    ∑ i, m i*sin (θ i+t) = (∑ i, m i*cos (θ i))*sin t + (∑ i, m i*sin (θ i))*cos t := by
  simp only [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [sin_add]; ring

structure Equilibrium (m θ : ι → ℝ) (L : ℝ) : Prop where
  pos : ∀ i, 0 < m i
  unit : ∑ i, m i = 1
  span : ∀ i j, |θ j - θ i| < 2*π
  cx : ∑ i, m i * cos (θ i) = 0
  cy : ∑ i, m i * sin (θ i) = 0
  row : ∀ i, ∑ j, m j * potential θ i j = L
  tan : ∀ i, ∑ j, m j * pull (θ j - θ i) = 0

variable {m θ φ : ι → ℝ} {L : ℝ}

theorem Equilibrium.second (e : Equilibrium m θ L) (large : 5/8 ≤ L) (t : ℝ) :
    ∑ i, m i*cos (θ i+t)^2 ≤ 7/12 := by
  apply moment_cos (θ:=fun i => θ i+t) (r:=fun i j => chord (θ j - θ i)) (L:=L)
    e.pos e.unit _ _ _ _ _ _ e.row _ large
  · intro i j
    rw [← chord_neg, neg_sub]
  · intro i j
    by_cases h : θ j - θ i = 0
    · simp [h,chord]
    · exact (chord_pos h (e.span i j)).le
  · exact fun i j => chord_le _
  · intro i j
    rw [add_sub_add_right_eq_sub, chord_sq, ← cos_neg (θ j-θ i), neg_sub]
  · rw [rot_c, e.cx, e.cy]; ring
  · rw [rot_s, e.cx, e.cy]; ring
  · intro i
    simp only [add_sub_add_right_eq_sub]
    exact e.tan i

theorem Equilibrium.projection (e : Equilibrium m θ L) (large : 5/8 ≤ L) (d : ι → ℝ) :
    projX m θ d^2 + projY m θ d^2 ≤ variance m d * (7/12) := by
  obtain ⟨t,h⟩ := rotate_x (projX m θ d) (projY m θ d)
  have he : ∑ i, m i * (d i * cos (θ i+t)) =
      projX m θ d * cos t - projY m θ d * sin t := by
    unfold projX projY
    simp only [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [cos_add]; ring
  rw [← h, ← he]
  exact (weighted_cs e.pos d (fun i => cos (θ i+t))).trans
    (mul_le_mul_of_nonneg_left (e.second large t)
      (sum_nonneg fun i _ => mul_nonneg (e.pos i).le (sq_nonneg _)))

theorem Equilibrium.centroid (e : Equilibrium m θ L) (d : ι → ℝ) (s : ℝ)
    (diff : ∀ i, φ i = θ i + d i + s) :
    cost (kin φ) m ≤ variance m d ∧
    (5/8 ≤ L → cost (kin φ) m ≤ variance m d * (43/48)) := by
  obtain ⟨u,h⟩ := rotate_y (∑ i, m i * cos (φ i)) (∑ i, m i * sin (φ i))
  rw [← rot_s] at h
  let t := s + u
  have he (i : ι) : φ i + u = θ i + t + d i := by rw [diff]; unfold t; ring
  rw [kin_cost, ← h]
  simp only [he]
  have cy : ∑ i, m i*sin (θ i+t) = 0 := by rw [rot_s, e.cx, e.cy]; ring
  constructor
  · let f (i : ι) := sin (θ i+t+d i)-sin (θ i+t)
    have h₁ (i : ι) : f i^2 ≤ d i^2 := by
      apply sq_le_sq.mpr
      simpa [f] using abs_sin_sub_sin_le (θ i+t+d i) (θ i+t)
    have h₂ := weighted_cs e.pos f (fun _ => 1)
    simp only [one_pow, mul_one, e.unit] at h₂
    have h₃ : ∑ i, m i * f i = ∑ i, m i * sin (θ i + t + d i) := by
      simp only [f, mul_sub, sum_sub_distrib, cy, sub_zero]
    rw [h₃] at h₂
    exact h₂.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (e.pos i).le)
  · intro large
    exact centroid_sum (θ:=fun i => θ i+t) e.pos e.unit cy (e.second large t) d

end
end Heptagon

/- Comparison.lean -/
namespace Heptagon
open Real Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

def corrected (b : ℝ) (θ : ι → ℝ) (i j : ι) := potential θ i j - b * kin θ i j
def coeff (L : ℝ) := if 5/8 ≤ L then (1:ℝ)/6 else 1/8

theorem cost_corrected (m θ : ι → ℝ) (b : ℝ) :
    cost (corrected b θ) m = cost (potential θ) m - b * cost (kin θ) m := by
  unfold cost corrected
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {m θ φ : ι → ℝ} {L : ℝ}

theorem Equilibrium.compare (e : Equilibrium m θ L) (order : follows θ φ) :
    L ≤ cost (corrected (coeff L) φ) m ∧
    (cost (potential φ) m ≤ L → ∃ s, ∀ i, φ i = θ i + s) := by
  let s := ∑ i, m i * (φ i - θ i)
  let d (i : ι) := φ i - θ i - s
  have zero : ∑ i, m i * d i = 0 := by
    simp only [d,mul_sub (m _) (_ - _) s, sum_sub_distrib, ← sum_mul, e.unit, one_mul]
    exact sub_self s
  have diff (i j : ι) : φ j - φ i - (θ j - θ i) = d j - d i := by unfold d; ring
  have cen := e.centroid (φ:=φ) d s (fun i => by unfold d; ring)
  have vn (i : ι) : 0 ≤ m i*d i^2 := mul_nonneg (e.pos i).le (sq_nonneg _)
  have v : 0 ≤ variance m d := sum_nonneg fun i _ => vn i
  have first := energy_sum (a:=1) (b:=0) e.pos e.unit e.cx e.cy e.row e.tan order diff zero
    (by intro t; unfold polyK; nlinarith [neg_one_le_cos t, sq_nonneg ((1+cos t)/2)])
  constructor
  · rw [cost_corrected]
    by_cases large : 5/8 ≤ L
    · have h := energy_sum (a:=1039/864+5/9*(7/12)) (b:=5/9) e.pos e.unit e.cx e.cy e.row e.tan
        order diff zero (by intro t; linarith only [poly_support t])
      rw [coeff, if_pos large]
      linarith only [h, e.projection large d, cen.2 large, v]
    · rw [coeff, if_neg large]
      linarith only [first, cen.1]
  · intro h
    have vz : ∑ i, m i*d i^2 = 0 := show variance m d = 0 by linarith only [v,h,first]
    refine ⟨s,fun i => ?_⟩
    have eq := (sum_eq_zero_iff_of_nonneg fun j _ => vn j).mp vz i (mem_univ i)
    have dz := sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left (e.pos i).ne')
    unfold d at dz
    linarith

theorem corrected_max {b : ℝ} (pos : ∀ i, 0 < m i) (unit : ∑ i, m i = 1)
    (cx : ∑ i, m i*cos (θ i) = 0) (cy : ∑ i, m i*sin (θ i) = 0)
    (row : ∀ i, ∑ j, m j * potential θ i j = L)
    (cp : ∀ i j, i ≠ j → 0 < chord (θ j-θ i))
    (bounds : (b=1/8 ∧ L < 5/8) ∨ (b=1/6 ∧ L < 3293/5000))
    {p : ι → ℝ} (pu : ∑ i, p i = 1) :
    cost (corrected b θ) p ≤ L ∧ (L ≤ cost (corrected b θ) p → p=m) := by
  refine max_mass (m:=m) ?_ pos pu unit ?_ ?_
  · intro i j
    unfold corrected potential kin
    rw [← chord_neg (θ j-θ i), ← cos_neg (θ j-θ i), neg_sub]
  · intro i
    have cr := kin_row m θ (fun _ => 1) i
    simp only [one_mul,projX,projY,cx,cy,mul_zero,add_zero] at cr
    have h (j : ι) : m j*corrected b θ i j =
        m j*potential θ i j - b*(m j*kin θ i j) := by unfold corrected; ring
    simp only [h, sum_sub_distrib, ← mul_sum, cr, row, mul_zero, sub_zero]
  · intro i j ij
    have h := cp i j ij
    have hs := chord_sq (θ j-θ i)
    unfold corrected potential kin
    rcases bounds with ⟨rfl,lt⟩|⟨rfl,lt⟩
    · linarith only [hs,lt,low_kernel h]
    · linarith only [hs,lt,high_kernel h]

theorem Equilibrium.cost_self (e : Equilibrium m θ L) :
    cost (potential θ) m = L := by
  unfold cost
  simp only [mul_assoc, ← mul_sum, e.row, ← sum_mul, e.unit, one_mul]

end
end Heptagon

/- Taylor.lean -/
namespace Heptagon
open Real Set
noncomputable section

private theorem from_deriv (f g : ℝ → ℝ) (zero : f 0 = 0)
    (diff : ∀ x, HasDerivAt f (g x) x)
    (nonneg : ∀ x, 0 ≤ x → 0 ≤ g x) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
  have mono := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
    (show ContinuousOn f (Ici 0) from fun z _ => (diff z).continuousAt.continuousWithinAt)
    (fun z _ => (diff z).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [(diff z).deriv]; exact nonneg z (interior_subset hz))
  have h := mono (show (0:ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) (show t ∈ Ici 0 from ht) ht
  rwa [zero] at h

def approxSin (x : ℝ) := x - x^3/6 + x^5/120 - x^7/5040

theorem lower_sin (t : ℝ) (ht : 0 ≤ t) : approxSin t ≤ sin t := by
  have h3 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ sin x - (x - x^3/6) :=
    sub_nonneg.mpr (sin_ge_sub_cube hx)
  have h4 := from_deriv (fun x => 1 - x^2/2 + x^4/24 - cos x)
    (fun x => sin x - (x - x^3/6)) (by norm_num) (by
      intro x
      have k := hasDerivAt_const x (1:ℝ)
      have u := hasDerivAt_id' x
      have p := fun (n : ℕ) (a : ℝ) => (u.pow n).div_const a
      convert! (((k.sub (p 2 2)).add (p 4 24)).sub (hasDerivAt_cos x)) using 1
      simp
      ring) h3
  have h5 := from_deriv (fun x => x - x^3/6 + x^5/120 - sin x)
    (fun x => 1 - x^2/2 + x^4/24 - cos x) (by norm_num) (by
      intro x
      have u := hasDerivAt_id' x
      have p := fun (n : ℕ) (a : ℝ) => (u.pow n).div_const a
      convert! (((u.sub (p 3 6)).add (p 5 120)).sub (hasDerivAt_sin x)) using 1
      simp
      ring) h4
  have h6 := from_deriv (fun x => cos x - 1 + x^2/2 - x^4/24 + x^6/720)
    (fun x => x - x^3/6 + x^5/120 - sin x) (by norm_num) (by
      intro x
      have k := hasDerivAt_const x (1:ℝ)
      have u := hasDerivAt_id' x
      have p := fun (n : ℕ) (a : ℝ) => (u.pow n).div_const a
      convert! (((((hasDerivAt_cos x).sub k).add (p 2 2)).sub (p 4 24)).add (p 6 720)) using 1
      simp
      ring) h5
  have h7 := from_deriv (fun x => sin x - x + x^3/6 - x^5/120 + x^7/5040)
    (fun x => cos x - 1 + x^2/2 - x^4/24 + x^6/720) (by norm_num) (by
      intro x
      have u := hasDerivAt_id' x
      have p := fun (n : ℕ) (a : ℝ) => (u.pow n).div_const a
      convert! (((((hasDerivAt_sin x).sub u).add (p 3 6)).sub (p 5 120)).add (p 7 5040)) using 1
      simp
      ring) h6
  unfold approxSin
  linarith only [h7 t ht]

def regularEnergy : ℝ := (2/7) * (1/(2*sin (π/7)) + 1/(2*sin (2*π/7)) + 1/(2*sin (3*π/7)))

theorem regular_bound : regularEnergy < 3293/5000 := by
  have h1 : approxSin (1*3.1415/7 : ℝ) ≤ sin (π/7) :=
    (lower_sin _ (by norm_num)).trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_gt_d4]))
  have i1 := one_div_le_one_div_of_le (show 0 < 2 * approxSin (1*3.1415/7 : ℝ) by norm_num [approxSin])
    (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have h2 : approxSin (2*3.1415/7 : ℝ) ≤ sin (2*π/7) :=
    (lower_sin _ (by norm_num)).trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_gt_d4]))
  have i2 := one_div_le_one_div_of_le (show 0 < 2 * approxSin (2*3.1415/7 : ℝ) by norm_num [approxSin])
    (mul_le_mul_of_nonneg_left h2 (by norm_num))
  have h3 : approxSin (3*3.1415/7 : ℝ) ≤ sin (3*π/7) :=
    (lower_sin _ (by norm_num)).trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [pi_pos]) (by linarith [pi_pos]) (by linarith [pi_gt_d4]))
  have i3 := one_div_le_one_div_of_le (show 0 < 2 * approxSin (3*3.1415/7 : ℝ) by norm_num [approxSin])
    (mul_le_mul_of_nonneg_left h3 (by norm_num))
  unfold regularEnergy
  norm_num [approxSin] at i1 i2 i3 ⊢
  linarith only [i1,i2,i3]

end
end Heptagon

/- Regular.lean -/

namespace Heptagon
open Real Finset
noncomputable section

abbrev I := Fin 7
def reg (i : I) := (i.val:ℝ) * (2*π/7)
def uniform (_ : I) : ℝ := 1/7

theorem uniform_sum : ∑ i, uniform i = 1 := by norm_num [uniform]

theorem reg_mono : StrictMono reg := by
  intro i j ij
  have v : (i.val:ℝ) < j.val := by exact_mod_cast (show i.val < j.val from ij)
  exact mul_lt_mul_of_pos_right v (by positivity)

theorem reg_range (i : I) : 0 ≤ reg i ∧ reg i < 2*π := by
  have h : (i.val:ℝ) < 7 := by exact_mod_cast i.isLt
  unfold reg
  constructor
  · positivity
  · linarith only [mul_lt_mul_of_pos_right h pi_pos]

theorem reg_span (i j : I) : |reg j-reg i| < 2*π := by
  rw [abs_lt]
  constructor <;> linarith [reg_range i,reg_range j]

theorem reg_add (i j : I) :
    reg (i+j) = reg i + reg j ∨ reg (i+j) = reg i + reg j - 2*π := by
  have h : (i+j).val = i.val+j.val ∨ (i+j).val + 7 = i.val+j.val := by
    rw [Fin.val_add]
    omega
  unfold reg
  rcases h with h|h
  · left; rw [h, Nat.cast_add]; ring
  · have eq : ((i+j).val:ℝ)+7 = (i.val:ℝ)+j.val := by exact_mod_cast h
    right; rw [show ((i+j).val:ℝ) = i.val + (j.val:ℝ) - 7 by linarith]; ring

theorem regular_center :
    (∑ i, uniform i*cos (reg i)) = 0 ∧ (∑ i, uniform i*sin (reg i)) = 0 := by
  let X := ∑ i, uniform i*cos (reg i)
  let Y := ∑ i, uniform i*sin (reg i)
  let t := reg 1
  have c : X*cos t - Y*sin t = X := by
    unfold X Y
    rw [← rot_c, ← Equiv.sum_comp (Equiv.addRight (1:I)) (fun i => uniform i*cos (reg i))]
    apply sum_congr rfl
    intro i _
    change (1:ℝ)/7*cos (reg i+reg 1) = 1/7*cos (reg (i+1))
    rcases reg_add i 1 with h|h
    · rw [h]
    · rw [h,cos_sub_two_pi]
  have s : X*sin t + Y*cos t = Y := by
    unfold X Y
    rw [← rot_s, ← Equiv.sum_comp (Equiv.addRight (1:I)) (fun i => uniform i*sin (reg i))]
    apply sum_congr rfl
    intro i _
    change (1:ℝ)/7*sin (reg i+reg 1) = 1/7*sin (reg (i+1))
    rcases reg_add i 1 with h|h
    · rw [h]
    · rw [h,sin_sub_two_pi]
  have tp : 0 < t := by norm_num [t,reg]; positivity
  have cp := chord_pos tp.ne' (by rw [abs_of_pos tp]; exact (reg_range 1).2)
  have lc : cos t < 1 := by nlinarith [chord_sq t]
  have ct : 0 < 2-2*cos t := by linarith
  have ex : X*(2-2*cos t)=0 := by
    linear_combination (cos t-1)*c + sin t*s - X*(sin_sq_add_cos_sq t)
  have ey : Y*(2-2*cos t)=0 := by
    linear_combination -sin t*c + (cos t-1)*s - Y*(sin_sq_add_cos_sq t)
  exact ⟨(mul_eq_zero.mp ex).resolve_right ct.ne', (mul_eq_zero.mp ey).resolve_right ct.ne'⟩

private theorem reg_chord (i j : I) : chord (reg (j+i)-reg i) = chord (reg j) := by
  rcases reg_add j i with h|h
  · rw [h,add_sub_cancel_right]
  · have hn := reg_range j
    rw [h,show reg j + reg i - 2*π - reg i = reg j - 2*π by ring, chord,chord,
        abs_of_neg (by linarith : reg j-2*π < 0),abs_of_nonneg hn.1,
        show -(reg j - 2*π)/2 = π - reg j/2 by ring, sin_pi_sub]

theorem reg_row (i : I) : ∑ j, uniform j * potential reg i j = regularEnergy := by
  rw [← Equiv.sum_comp (Equiv.addRight i) (fun j => uniform j * potential reg i j)]
  have he (j : I) : uniform (j+i)*potential reg i (j+i) =
      (1/7:ℝ)*(1/(2*sin (j.val*π/7))) := by
    unfold uniform potential
    rw [reg_chord, chord, abs_of_nonneg (reg_range j).1,
      show reg j/2 = j.val*π/7 by unfold reg; ring]
  change ∑ j, uniform (j+i)*potential reg i (j+i) = _
  simp only [he]
  have hs (x : ℝ) : sin ((7-x)*π/7) = sin (x*π/7) := by
    rw [show (7-x)*π/7 = π - x*π/7 by ring,sin_pi_sub]
  have h₄ : sin (4*π/7) = sin (3*π/7) := by convert hs 3 using 2; ring
  have h₅ : sin (5*π/7) = sin (2*π/7) := by convert hs 2 using 2; ring
  have h₆ : sin (6*π/7) = sin (π/7) := by convert hs 1 using 2 <;> ring
  norm_num [I,Fin.sum_univ_succ,regularEnergy,h₄,h₅,h₆]
  ring

end
end Heptagon

/- Cyclic.lean -/
namespace Heptagon
open Real Finset
noncomputable section

def turn (θ : I → ℝ) (i : I) := θ (i+1) + if i=6 then 2*π else 0

theorem same_order {θ φ : I → ℝ} (a : StrictMono θ) (b : StrictMono φ)
    (u : ∀ i j, |θ j-θ i| < 2*π) (v : ∀ i j, |φ j-φ i| < 2*π) : follows θ φ := by
  intro i j
  rcases lt_trichotomy i j with ij|ij|ij
  · exact Or.inl ⟨sub_pos.mpr (a ij), (abs_lt.mp (u i j)).2,
                  sub_pos.mpr (b ij), (abs_lt.mp (v i j)).2⟩
  · exact Or.inr (Or.inr (by simp [ij]))
  · right; left
    rw [neg_sub,neg_sub]
    exact ⟨sub_pos.mpr (a ij), (abs_lt.mp (u j i)).2,
           sub_pos.mpr (b ij), (abs_lt.mp (v j i)).2⟩

theorem turn_order {θ : I → ℝ} (a : StrictMono θ) (u : ∀ i j, |θ j-θ i| < 2*π) :
    follows θ (turn θ) := by
  have aux {i j : I} (h : i < j) : 0 < turn θ j - turn θ i ∧ turn θ j - turn θ i < 2*π := by
    have hi : i ≠ 6 := (by decide : ∀ i j : Fin 7, i < j → i ≠ 6) i j h
    unfold turn
    rw [if_neg hi]
    by_cases hj : j=6
    · rw [if_pos hj,hj,show (6:I)+1=0 by decide]
      have hp := a (show (0:I) < i+1 from (by decide : ∀ i : Fin 7, i ≠ 6 → 0 < i + 1) i hi)
      constructor <;> linarith [(abs_lt.mp (u 0 (i+1))).2]
    · rw [if_neg hj]
      have hp := a (show i+1 < j+1 from (by decide : ∀ i j : Fin 7, i < j → j ≠ 6 → i + 1 < j + 1) i j h hj)
      constructor <;> linarith [(abs_lt.mp (u (i+1) (j+1))).2]
  apply same_order a (fun i j h => sub_pos.mp (aux h).1) u
  intro i j
  rcases lt_trichotomy i j with ij|ij|ij
  · rw [abs_of_pos (aux ij).1]; exact (aux ij).2
  · simp [ij,pi_pos]
  · rw [abs_sub_comm,abs_of_pos (aux ij).1]; exact (aux ij).2

theorem turn_reindex (θ : I → ℝ) (i j : I) :
    cos (turn θ j - turn θ i) = cos (θ (j+1) - θ (i+1)) := by
  unfold turn
  by_cases hi : i=6 <;> by_cases hj : j=6 <;> simp only [hi,hj,ite_true,ite_false,add_zero]
  all_goals first
    | rw [add_sub_add_right_eq_sub]
    | rw [add_sub_right_comm,cos_add_two_pi]
    | rw [← sub_sub,cos_sub_two_pi]

theorem turn_cost (θ m : I → ℝ) (strict : StrictMono θ) (u : ∀ i j, |θ j-θ i| < 2*π)
    (b : ℝ) :
    cost (corrected b (turn θ)) m = cost (corrected b θ) (fun i => m (i-1)) := by
  have rc (i j : I) : chord (turn θ j - turn θ i) = chord (θ (j+1) - θ (i+1)) := by
    have sq := chord_sq (turn θ j-turn θ i)
    rw [turn_reindex, ← chord_sq] at sq
    by_cases h : i=j
    · simp [h]
    have hn : θ (j+1) - θ (i+1) ≠ 0 :=
      sub_ne_zero.mpr (strict.injective.ne (by simpa using Ne.symm h))
    have p := chord_pos hn (u (i+1) (j+1))
    have p' : 0 < chord (turn θ j - turn θ i) := by
      rcases turn_order strict u i j with ⟨_,_,a,c⟩|⟨_,_,a,c⟩|⟨e,_⟩
      · exact chord_pos a.ne' (by rwa [abs_of_pos a])
      · exact chord_pos (by linarith) (by rwa [abs_of_neg (by linarith)])
      · exact False.elim (h (strict.injective (sub_eq_zero.mp e).symm))
    nlinarith
  let f (i j : I) := m (i-1) * m (j-1) * corrected b θ i j
  have e (i j : I) : m i*m j*corrected b (turn θ) i j = f (i+1) (j+1) := by
    simp only [f, add_sub_cancel_right, corrected, potential, kin, rc, turn_reindex]
  unfold cost
  simp only [e]
  have sum_shift (g : I → ℝ) : ∑ i, g (i+1) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight (1:I)) g
  simp_rw [sum_shift (f (_+1))]
  exact sum_shift (fun i => ∑ j, f i j)

theorem cyclic_result {m θ : I → ℝ}
    (mass : ∀ i, m (i+1) = m i) (gap : ∃ s, ∀ i, turn θ i = θ i+s) :
    (∀ i, m i = m 0) ∧ (∀ i, θ i = θ 0 + reg i) := by
  obtain ⟨s,hs⟩ := gap
  have step (i : I) : θ (i+1) + (if i=6 then 2*π else 0) = θ i + s := hs i
  have h0 : θ 1 = θ 0 + s := by have e := step 0; rw [if_neg (by decide), add_zero] at e; exact e
  have h1 : θ 2 = θ 1 + s := by have e := step 1; rw [if_neg (by decide), add_zero] at e; exact e
  have h2 : θ 3 = θ 2 + s := by have e := step 2; rw [if_neg (by decide), add_zero] at e; exact e
  have h3 : θ 4 = θ 3 + s := by have e := step 3; rw [if_neg (by decide), add_zero] at e; exact e
  have h4 : θ 5 = θ 4 + s := by have e := step 4; rw [if_neg (by decide), add_zero] at e; exact e
  have h5 : θ 6 = θ 5 + s := by have e := step 5; rw [if_neg (by decide), add_zero] at e; exact e
  have h6 : θ 0 + 2*π = θ 6 + s := by exact step 6
  constructor
  · intro i
    fin_cases i
    · rfl
    · exact mass 0
    · exact (mass 1).trans (mass 0)
    · exact (mass 2).trans ((mass 1).trans (mass 0))
    · exact (mass 3).trans ((mass 2).trans ((mass 1).trans (mass 0)))
    · exact (mass 4).trans ((mass 3).trans ((mass 2).trans ((mass 1).trans (mass 0))))
    · exact (mass 5).trans ((mass 4).trans ((mass 3).trans ((mass 2).trans ((mass 1).trans (mass 0)))))
  · intro i
    fin_cases i <;> norm_num [reg] <;> linarith!
end
end Heptagon

/- Ordered.lean -/

namespace Heptagon
open Real Finset
noncomputable section

theorem ordered {m θ : I → ℝ} {L : ℝ} (e : Equilibrium m θ L) (strict : StrictMono θ) :
    (∀ i, m i = m 0) ∧ (∀ i, θ i = θ 0 + reg i) := by
  have bound : (coeff L=1/8 ∧ L < 5/8) ∨ (coeff L=1/6 ∧ L < 3293/5000) := by
    by_cases large : 5/8 ≤ L
    · have h := (e.compare (same_order strict reg_mono e.span reg_span)).1
      have hb : coeff L = 1/6 := if_pos large
      rw [hb] at h
      have upper := (corrected_max (m:=uniform) (θ:=reg) (b:=1/6)
        (fun i => by norm_num [uniform]) uniform_sum regular_center.1 regular_center.2 reg_row
        (fun i j ij => chord_pos (sub_ne_zero.mpr (reg_mono.injective.ne ij.symm)) (reg_span i j))
        (Or.inr ⟨rfl,regular_bound⟩) e.unit).1
      exact Or.inr ⟨hb,(h.trans upper).trans_lt regular_bound⟩
    · exact Or.inl ⟨if_neg large,lt_of_not_ge large⟩
  have unit : ∑ i : I, m (i-1) = 1 := by
    rw [← Equiv.sum_comp (Equiv.addRight (1:I)) (fun i => m (i-1))]
    simpa using e.unit
  have h := e.compare (turn_order strict e.span)
  have lower := h.1
  rw [turn_cost θ m strict e.span] at lower
  have equal := (corrected_max e.pos e.unit e.cx e.cy e.row
    (fun i j ij => chord_pos (sub_ne_zero.mpr (strict.injective.ne ij.symm)) (e.span i j))
    bound (p:=fun i => m (i-1)) unit).2 lower
  have ms (i : I) : m (i+1) = m i := by
    simpa using (congrFun equal (i+1)).symm
  have hc := turn_cost θ m strict e.span 0
  rw [equal, cost_corrected, cost_corrected, zero_mul, zero_mul, sub_zero, sub_zero,
      e.cost_self] at hc
  exact cyclic_result ms (h.2 hc.le)

end
end Heptagon

/- Force.lean -/

namespace Heptagon
open Real Finset
noncomputable section

def distance (x y : ℝ) : ℝ := √((cos y - cos x)^2 + (sin y - sin x)^2)

def accel (m θ : I → ℝ) (i j : I) (f : ℝ → ℝ) :=
  m j * (f (θ j) - f (θ i)) / distance (θ i) (θ j)^3

theorem distance_chord (x y : ℝ) (h : |y-x| < 2*π) : distance x y = chord (y-x) := by
  have hc : 0 ≤ chord (y-x) := by
    by_cases hz : y-x = 0
    · simp [hz,chord]
    · exact (chord_pos hz h).le
  have eq : (cos y - cos x)^2 + (sin y - sin x)^2 = chord (y-x)^2 := by
    rw [chord_sq, cos_sub]
    linarith only [sin_sq_add_cos_sq x,sin_sq_add_cos_sq y]
  rw [distance, eq, sqrt_sq hc]

theorem force_components {m θ : I → ℝ} {μ : ℝ}
    (span : ∀ i j, |θ j-θ i| < 2*π)
    (fx : ∀ i, ∑ j ∈ univ.erase i, accel m θ i j cos = -μ*cos (θ i))
    (fy : ∀ i, ∑ j ∈ univ.erase i, accel m θ i j sin = -μ*sin (θ i)) (i : I) :
    (∑ j, m j * potential θ i j) = 2*μ ∧ (∑ j, m j * pull (θ j-θ i)) = 0 := by
  have ax : (∑ j, accel m θ i j cos) = -μ*cos (θ i) := by
    rw [← sum_erase_add _ _ (mem_univ i),fx]
    simp [accel]
  have ay : (∑ j, accel m θ i j sin) = -μ*sin (θ i) := by
    rw [← sum_erase_add _ _ (mem_univ i),fy]
    simp [accel]
  have radial (j : I) : m j*potential θ i j =
      (-2*cos (θ i))*accel m θ i j cos + (-2*sin (θ i))*accel m θ i j sin := by
    unfold accel potential
    rw [distance_chord _ _ (span i j)]
    have id : chord (θ j-θ i)^2 =
        -2*cos (θ i)*(cos (θ j)-cos (θ i)) - 2*sin (θ i)*(sin (θ j)-sin (θ i)) := by
      rw [chord_sq,cos_sub]
      linarith only [sin_sq_add_cos_sq (θ i)]
    by_cases hz : chord (θ j-θ i) = 0
    · simp [hz]
    field_simp
    linarith only [congrArg (fun x : ℝ => m j*x) id]
  have tang (j : I) : m j*pull (θ j-θ i) =
      cos (θ i)*accel m θ i j sin - sin (θ i)*accel m θ i j cos := by
    unfold pull accel
    rw [distance_chord _ _ (span i j), sin_sub]
    ring
  constructor
  · simp only [radial, sum_add_distrib, ← mul_sum, ax, ay]
    linarith only [congrArg (fun z : ℝ => μ*z) (sin_sq_add_cos_sq (θ i))]
  · simp only [tang, sum_sub_distrib, ← mul_sum, ax, ay]
    ring

theorem normalize_equilibrium {m θ : I → ℝ} {μ : ℝ}
    (pos : ∀ i, 0 < m i) (span : ∀ i j, |θ j-θ i| < 2*π)
    (cx : ∑ i, m i*cos (θ i) = 0)
    (cy : ∑ i, m i*sin (θ i) = 0)
    (fx : ∀ i, ∑ j ∈ univ.erase i, accel m θ i j cos = -μ*cos (θ i))
    (fy : ∀ i, ∑ j ∈ univ.erase i, accel m θ i j sin = -μ*sin (θ i))
    (σ : Equiv.Perm I) :
    Equilibrium (fun i => (∑ j, m j)⁻¹ * m (σ i)) (θ ∘ σ) ((∑ j, m j)⁻¹ * (2*μ)) := by
  have hp : 0 < ∑ j, m j := sum_pos (fun j _ => pos j) univ_nonempty
  have reindex (f : I → ℝ) :
      ∑ i, ((∑ j, m j)⁻¹ * m (σ i)) * f (σ i) = (∑ j, m j)⁻¹ * ∑ i, m i * f i := by
    simp only [mul_assoc, ← mul_sum, Equiv.sum_comp σ (fun i => m i * f i)]
  refine ⟨fun i => mul_pos (inv_pos.mpr hp) (pos (σ i)), ?_,
    fun i j => span (σ i) (σ j), ?_, ?_, ?_, ?_⟩
  · rw [← mul_sum, Equiv.sum_comp σ m, inv_mul_cancel₀ hp.ne']
  · simpa only [Function.comp_apply,cx,mul_zero] using reindex (fun i => cos (θ i))
  · simpa only [Function.comp_apply,cy,mul_zero] using reindex (fun i => sin (θ i))
  · intro i
    have h := reindex (fun j => potential θ (σ i) j)
    rw [(force_components span fx fy (σ i)).1] at h
    exact h
  · intro i
    have h := reindex (fun j => pull (θ j - θ (σ i)))
    rw [(force_components span fx fy (σ i)).2, mul_zero] at h
    exact h
end
end Heptagon

/- SevenBody.lean -/

/-!
Seven angles in [0,2π), in arbitrary order, specify seven distinct unit-circle
positions. The two coordinate equations below are the original Newtonian
equations, with no normalization of masses. The rotation angle and relabelling
are part of the conclusion.
-/
namespace Heptagon
open Real Finset

theorem seven_body
    (m θ : Fin 7 → ℝ) (μ : ℝ)
    (pos : ∀ i, 0 < m i)
    (rangeθ : ∀ i, 0 ≤ θ i ∧ θ i < 2 * π)
    (distinct : Function.Injective θ)
    (cx : ∑ i, m i * cos (θ i) = 0)
    (cy : ∑ i, m i * sin (θ i) = 0)
    (fx : ∀ i, ∑ j ∈ univ.erase i,
      m j * (cos (θ j) - cos (θ i)) /
        (√((cos (θ j) - cos (θ i))^2 + (sin (θ j) - sin (θ i))^2))^3 = -μ * cos (θ i))
    (fy : ∀ i, ∑ j ∈ univ.erase i,
      m j * (sin (θ j) - sin (θ i)) /
        (√((cos (θ j) - cos (θ i))^2 + (sin (θ j) - sin (θ i))^2))^3 = -μ * sin (θ i)) :
    (∀ i j, m i = m j) ∧
    ∃ (σ : Equiv.Perm (Fin 7)) (α : ℝ), ∀ i, θ (σ i) = α + (i.val:ℝ) * (2*π/7) := by
  let σ := Tuple.sort θ
  have span (i j : Fin 7) : |θ j-θ i| < 2*π := by
    rw [abs_lt]
    constructor <;> linarith [rangeθ i,rangeθ j]
  have strict : StrictMono (θ ∘ σ) := by
    intro i j ij
    exact lt_of_le_of_ne (Tuple.monotone_sort θ ij.le) ((distinct.comp σ.injective).ne ij.ne)
  have e := normalize_equilibrium (m:=m) (θ:=θ) (μ:=μ) pos span cx cy fx fy σ
  obtain ⟨equal,regular⟩ := ordered e strict
  have hp : 0 < ∑ j, m j := sum_pos (fun j _ => pos j) univ_nonempty
  constructor
  · intro i j
    have h := (equal (σ.symm i)).trans (equal (σ.symm j)).symm
    simp only [Equiv.apply_symm_apply] at h
    exact mul_left_cancel₀ (inv_pos.mpr hp).ne' h
  · exact ⟨σ, θ (σ 0), regular⟩

#print axioms seven_body
#check seven_body
end Heptagon

/- Cartesian.lean -/

/-! Equivalent coordinate version with no choice of angular coordinates in the hypotheses. -/
namespace Heptagon
open Real Finset

private theorem unit_angle {x y : ℝ} (h : x^2+y^2=1) :
    ∃ t : ℝ, (0 ≤ t ∧ t < 2*π) ∧ cos t=x ∧ sin t=y := by
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
  have hc := cos_arccos hx.1 hx.2
  have hs : sin (arccos x) = |y| := by
    rw [sin_arccos, show 1 - x^2 = y^2 by linarith, sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy] at hs
    exact ⟨arccos x, ⟨arccos_nonneg x, by linarith [arccos_le_pi x,pi_pos]⟩,hc,hs⟩
  · have hn := lt_of_not_ge hy
    rw [abs_of_neg hn] at hs
    have hp : 0 < arccos x := arccos_pos.mpr (by nlinarith [sq_pos_of_ne_zero hn.ne])
    refine ⟨2*π - arccos x, ⟨by linarith [arccos_le_pi x,pi_pos], by linarith⟩,?_,?_⟩
    · simp [cos_sub,hc]
    · simp [sin_sub,hs]

theorem seven_cartesian
    (m x y : Fin 7 → ℝ) (μ : ℝ)
    (pos : ∀ i, 0 < m i)
    (circle : ∀ i, x i ^ 2 + y i ^ 2 = 1)
    (distinct : Function.Injective (fun i => (x i,y i)))
    (cx : ∑ i, m i * x i = 0)
    (cy : ∑ i, m i * y i = 0)
    (fx : ∀ i, ∑ j ∈ univ.erase i, m j * (x j-x i) /
      (√((x j-x i)^2 + (y j-y i)^2))^3 = -μ*x i)
    (fy : ∀ i, ∑ j ∈ univ.erase i, m j * (y j-y i) /
      (√((x j-x i)^2 + (y j-y i)^2))^3 = -μ*y i) :
    (∀ i j, m i=m j) ∧ ∃ (σ : Equiv.Perm (Fin 7)) (α : ℝ), ∀ i,
      x (σ i) = cos (α + (i.val:ℝ)*(2*π/7)) ∧
      y (σ i) = sin (α + (i.val:ℝ)*(2*π/7)) := by
  choose θ ht hc hs using fun i => unit_angle (circle i)
  have inj : Function.Injective θ := by
    intro i j ij
    apply distinct
    change (x i, y i) = (x j, y j)
    rw [← hc i, ← hs i, ij, hc, hs]
  obtain ⟨equal,σ,α,angles⟩ := seven_body m θ μ pos ht inj
    (by simp only [hc]; exact cx) (by simp only [hs]; exact cy)
    (by simp only [hc,hs]; exact fx) (by simp only [hc,hs]; exact fy)
  exact ⟨equal,σ,α,fun i => by rw [← angles i,hc,hs]; exact ⟨rfl,rfl⟩⟩

#print axioms seven_cartesian
#check seven_cartesian
end Heptagon
