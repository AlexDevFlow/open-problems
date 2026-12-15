import Mathlib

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
