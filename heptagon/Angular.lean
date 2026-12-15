import Curve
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
