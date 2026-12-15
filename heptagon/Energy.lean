import Angular
import Moment
import Mass
import Centroid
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
