import Force

/-!
Seven angles in [0,2π), in arbitrary order, specify seven distinct unit-circle
positions. The two coordinate equations below are the original Newtonian
equations, with no normalization of masses. The rotation angle and relabelling
are part of the conclusion.
-/
namespace Heptagon
open Real Finset

theorem seven_body
    (m θ : Fin 7 → ℝ) (μ : ℝ)
    (pos : ∀ i, 0 < m i)
    (rangeθ : ∀ i, 0 ≤ θ i ∧ θ i < 2 * π)
    (distinct : Function.Injective θ)
    (cx : ∑ i, m i * cos (θ i) = 0)
    (cy : ∑ i, m i * sin (θ i) = 0)
    (fx : ∀ i, ∑ j ∈ univ.erase i,
      m j * (cos (θ j) - cos (θ i)) /
        (√((cos (θ j) - cos (θ i))^2 + (sin (θ j) - sin (θ i))^2))^3 = -μ * cos (θ i))
    (fy : ∀ i, ∑ j ∈ univ.erase i,
      m j * (sin (θ j) - sin (θ i)) /
        (√((cos (θ j) - cos (θ i))^2 + (sin (θ j) - sin (θ i))^2))^3 = -μ * sin (θ i)) :
    (∀ i j, m i = m j) ∧
    ∃ (σ : Equiv.Perm (Fin 7)) (α : ℝ), ∀ i, θ (σ i) = α + (i.val:ℝ) * (2*π/7) := by
  let σ := Tuple.sort θ
  have span (i j : Fin 7) : |θ j-θ i| < 2*π := by
    rw [abs_lt]
    constructor <;> linarith [rangeθ i,rangeθ j]
  have strict : StrictMono (θ ∘ σ) := by
    intro i j ij
    exact lt_of_le_of_ne (Tuple.monotone_sort θ ij.le) ((distinct.comp σ.injective).ne ij.ne)
  have e := normalize_equilibrium (m:=m) (θ:=θ) (μ:=μ) pos span cx cy fx fy σ
  obtain ⟨equal,regular⟩ := ordered e strict
  have hp : 0 < ∑ j, m j := sum_pos (fun j _ => pos j) univ_nonempty
  constructor
  · intro i j
    have h := (equal (σ.symm i)).trans (equal (σ.symm j)).symm
    simp only [Equiv.apply_symm_apply] at h
    exact mul_left_cancel₀ (inv_pos.mpr hp).ne' h
  · exact ⟨σ, θ (σ 0), regular⟩

#print axioms seven_body
#check seven_body
end Heptagon
