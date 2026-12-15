import Mathlib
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
