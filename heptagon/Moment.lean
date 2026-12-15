import Mathlib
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
