import Mathlib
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
