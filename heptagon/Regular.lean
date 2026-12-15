import Comparison
import Taylor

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
