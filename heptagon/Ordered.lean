import Cyclic

namespace Heptagon
open Real Finset
noncomputable section

theorem ordered {m θ : I → ℝ} {L : ℝ} (e : Equilibrium m θ L) (strict : StrictMono θ) :
    (∀ i, m i = m 0) ∧ (∀ i, θ i = θ 0 + reg i) := by
  have bound : (coeff L=1/8 ∧ L < 5/8) ∨ (coeff L=1/6 ∧ L < 3293/5000) := by
    by_cases large : 5/8 ≤ L
    · have h := (e.compare (same_order strict reg_mono e.span reg_span)).1
      have hb : coeff L = 1/6 := if_pos large
      rw [hb] at h
      have upper := (corrected_max (m:=uniform) (θ:=reg) (b:=1/6)
        (fun i => by norm_num [uniform]) uniform_sum regular_center.1 regular_center.2 reg_row
        (fun i j ij => chord_pos (sub_ne_zero.mpr (reg_mono.injective.ne ij.symm)) (reg_span i j))
        (Or.inr ⟨rfl,regular_bound⟩) e.unit).1
      exact Or.inr ⟨hb,(h.trans upper).trans_lt regular_bound⟩
    · exact Or.inl ⟨if_neg large,lt_of_not_ge large⟩
  have unit : ∑ i : I, m (i-1) = 1 := by
    rw [← Equiv.sum_comp (Equiv.addRight (1:I)) (fun i => m (i-1))]
    simpa using e.unit
  have h := e.compare (turn_order strict e.span)
  have lower := h.1
  rw [turn_cost θ m strict e.span] at lower
  have equal := (corrected_max e.pos e.unit e.cx e.cy e.row
    (fun i j ij => chord_pos (sub_ne_zero.mpr (strict.injective.ne ij.symm)) (e.span i j))
    bound (p:=fun i => m (i-1)) unit).2 lower
  have ms (i : I) : m (i+1) = m i := by
    simpa using (congrFun equal (i+1)).symm
  have hc := turn_cost θ m strict e.span 0
  rw [equal, cost_corrected, cost_corrected, zero_mul, zero_mul, sub_zero, sub_zero,
      e.cost_self] at hc
  exact cyclic_result ms (h.2 hc.le)

end
end Heptagon
