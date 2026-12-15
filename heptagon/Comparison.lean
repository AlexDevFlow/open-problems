import Rotation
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
