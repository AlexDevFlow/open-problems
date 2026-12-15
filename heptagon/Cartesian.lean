import SevenBody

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
