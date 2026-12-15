import Ordered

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
