import Energy
namespace Heptagon
open Real Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem rotate_y (x y : ℝ) :
    ∃ t : ℝ, (x*sin t + y*cos t)^2 = x^2 + y^2 := by
  let z : ℂ := ⟨y,x⟩
  have hx : ‖z‖ * sin z.arg = x := Complex.norm_mul_sin_arg z
  have hy : ‖z‖ * cos z.arg = y := Complex.norm_mul_cos_arg z
  use z.arg
  rw [← hx, ← hy]
  have h := sin_sq_add_cos_sq z.arg
  linear_combination (‖z‖^2 * (sin z.arg^2 + cos z.arg^2)) * h

theorem rotate_x (x y : ℝ) :
    ∃ t : ℝ, (x*cos t - y*sin t)^2 = x^2 + y^2 := by
  obtain ⟨t,h⟩ := rotate_y (-y) x
  exact ⟨t,by linarith⟩

theorem rot_c (m θ : ι → ℝ) (t : ℝ) :
    ∑ i, m i*cos (θ i+t) = (∑ i, m i*cos (θ i))*cos t - (∑ i, m i*sin (θ i))*sin t := by
  simp only [sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [cos_add]; ring

theorem rot_s (m θ : ι → ℝ) (t : ℝ) :
    ∑ i, m i*sin (θ i+t) = (∑ i, m i*cos (θ i))*sin t + (∑ i, m i*sin (θ i))*cos t := by
  simp only [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [sin_add]; ring

structure Equilibrium (m θ : ι → ℝ) (L : ℝ) : Prop where
  pos : ∀ i, 0 < m i
  unit : ∑ i, m i = 1
  span : ∀ i j, |θ j - θ i| < 2*π
  cx : ∑ i, m i * cos (θ i) = 0
  cy : ∑ i, m i * sin (θ i) = 0
  row : ∀ i, ∑ j, m j * potential θ i j = L
  tan : ∀ i, ∑ j, m j * pull (θ j - θ i) = 0

variable {m θ φ : ι → ℝ} {L : ℝ}

theorem Equilibrium.second (e : Equilibrium m θ L) (large : 5/8 ≤ L) (t : ℝ) :
    ∑ i, m i*cos (θ i+t)^2 ≤ 7/12 := by
  apply moment_cos (θ:=fun i => θ i+t) (r:=fun i j => chord (θ j - θ i)) (L:=L)
    e.pos e.unit _ _ _ _ _ _ e.row _ large
  · intro i j
    rw [← chord_neg, neg_sub]
  · intro i j
    by_cases h : θ j - θ i = 0
    · simp [h,chord]
    · exact (chord_pos h (e.span i j)).le
  · exact fun i j => chord_le _
  · intro i j
    rw [add_sub_add_right_eq_sub, chord_sq, ← cos_neg (θ j-θ i), neg_sub]
  · rw [rot_c, e.cx, e.cy]; ring
  · rw [rot_s, e.cx, e.cy]; ring
  · intro i
    simp only [add_sub_add_right_eq_sub]
    exact e.tan i

theorem Equilibrium.projection (e : Equilibrium m θ L) (large : 5/8 ≤ L) (d : ι → ℝ) :
    projX m θ d^2 + projY m θ d^2 ≤ variance m d * (7/12) := by
  obtain ⟨t,h⟩ := rotate_x (projX m θ d) (projY m θ d)
  have he : ∑ i, m i * (d i * cos (θ i+t)) =
      projX m θ d * cos t - projY m θ d * sin t := by
    unfold projX projY
    simp only [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [cos_add]; ring
  rw [← h, ← he]
  exact (weighted_cs e.pos d (fun i => cos (θ i+t))).trans
    (mul_le_mul_of_nonneg_left (e.second large t)
      (sum_nonneg fun i _ => mul_nonneg (e.pos i).le (sq_nonneg _)))

theorem Equilibrium.centroid (e : Equilibrium m θ L) (d : ι → ℝ) (s : ℝ)
    (diff : ∀ i, φ i = θ i + d i + s) :
    cost (kin φ) m ≤ variance m d ∧
    (5/8 ≤ L → cost (kin φ) m ≤ variance m d * (43/48)) := by
  obtain ⟨u,h⟩ := rotate_y (∑ i, m i * cos (φ i)) (∑ i, m i * sin (φ i))
  rw [← rot_s] at h
  let t := s + u
  have he (i : ι) : φ i + u = θ i + t + d i := by rw [diff]; unfold t; ring
  rw [kin_cost, ← h]
  simp only [he]
  have cy : ∑ i, m i*sin (θ i+t) = 0 := by rw [rot_s, e.cx, e.cy]; ring
  constructor
  · let f (i : ι) := sin (θ i+t+d i)-sin (θ i+t)
    have h₁ (i : ι) : f i^2 ≤ d i^2 := by
      apply sq_le_sq.mpr
      simpa [f] using abs_sin_sub_sin_le (θ i+t+d i) (θ i+t)
    have h₂ := weighted_cs e.pos f (fun _ => 1)
    simp only [one_pow, mul_one, e.unit] at h₂
    have h₃ : ∑ i, m i * f i = ∑ i, m i * sin (θ i + t + d i) := by
      simp only [f, mul_sub, sum_sub_distrib, cy, sub_zero]
    rw [h₃] at h₂
    exact h₂.trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (e.pos i).le)
  · intro large
    exact centroid_sum (θ:=fun i => θ i+t) e.pos e.unit cy (e.second large t) d

end
end Heptagon
