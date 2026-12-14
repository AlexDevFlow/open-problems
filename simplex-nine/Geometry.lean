import Statement
import Trees
namespace SimplexNine
open Finset OMA.Physics.monostable_homogeneous_simplex_dimension_nine
noncomputable section

def aug (v : Vertices) : (I → ℝ) →ₗ[ℝ] (ℝ × V) where
  toFun c := (∑ j, c j, ∑ j, c j • v j)
  map_add' c d := by simp [add_smul, sum_add_distrib]
  map_smul' t c := by simp [mul_sum, smul_sum, mul_smul]

theorem coordinates (v : Vertices) (hi : AffineIndependent ℝ v) :
    ∃ B : (ℝ × V) ≃ₗ[ℝ] (I → ℝ), ∀ c, B (∑ j, c j, ∑ j, c j • v j) = c := by
  have inj : Function.Injective (aug v) := by
    intro c d h
    funext j
    exact hi.eq_of_sum_eq_sum (s := univ) (w₁ := c) (w₂ := d)
      (congrArg Prod.fst h) (congrArg Prod.snd h) j (mem_univ _)
  have dim : Module.finrank ℝ (I → ℝ) = Module.finrank ℝ (ℝ × V) := by
    simp [V, I, Module.finrank_prod]
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  let e := LinearEquiv.ofBijective (aug v) ⟨inj, sur⟩
  exact ⟨e.symm, fun c => e.symm_apply_apply c⟩

lemma dot_comm (u v : V) : dot u v = dot v u := by simp [dot, mul_comm]
lemma dot_sub (a b c : V) : dot a (b - c) = dot a b - dot a c := by
  simp [dot, mul_sub, sum_sub_distrib]
lemma dot_scale (a b : V) (t : ℝ) : dot a (t • b) = t * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma dot_pos (a : V) (h : a ≠ 0) : 0 < dot a a := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun i _ => mul_self_nonneg (a i))
    ⟨k, mem_univ _, mul_self_pos.mpr hk⟩

lemma larger (a b : V) (h : a ≠ b) (e : Edge a b) : dot a a < dot b b := by
  have z := dot_pos (a - b) (sub_ne_zero.mpr h)
  rw [dot_sub, dot_comm _ a, dot_comm (a-b) b, dot_sub, dot_sub, dot_comm b a] at z
  unfold Edge at e
  linarith

theorem reduction (v : Vertices) (hi : AffineIndependent ℝ v)
    (r : I) (unique : ∀ i, stable v i → i = r) : ∃ u, Bad u r := by
  obtain ⟨B, inv⟩ := coordinates v hi
  have forward (t : ℝ) (x : V) :
      (∑ i, B (t,x) i) = t ∧ (∑ i, B (t,x) i • v i) = x := by
    have hh := B.injective (inv (B (t,x)))
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  let G := OMA.Physics.monostable_homogeneous_simplex_dimension_nine.centroid v
  have mean : B (1,G) = fun _ => (10:ℝ)⁻¹ := by
    simpa [G, OMA.Physics.monostable_homogeneous_simplex_dimension_nine.centroid, I, ← smul_sum] using inv (fun _ => (10:ℝ)⁻¹)
  have vert (j : I) : B (1,v j) = fun i => if i = j then 1 else 0 := by
    simpa [ite_smul] using inv (fun i => if i = j then (1:ℝ) else 0)
  let unit : Fin 9 → V := fun k j => if k = j then 1 else 0
  let u : I → V := fun i k => -10 * B (0,unit k) i
  have expansion (x : V) : (∑ k, x k • ((0,unit k) : ℝ × V)) = (0,x) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, unit]
  have linear (i : I) (x : V) : dot (u i) x = -10 * B (0,x) i := by
    rw [← expansion x, map_sum, Finset.sum_apply, mul_sum]
    exact sum_congr rfl fun k _ => by
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      dsimp [u]
      ring
  have eval (i : I) (x : V) : dot (u i) (x - G) = 1 - 10 * B (1,x) i := by
    rw [linear, show ((0,x-G) : ℝ × V) = (1,x) - (1,G) by simp, map_sub, mean, Pi.sub_apply]
    ring
  have pair (i j : I) : dot (u i) (v j - G) = 1 - 10 * (if i = j then 1 else 0) := by
    rw [eval, vert]
  have nz (i : I) : u i ≠ 0 := by
    intro h
    have t := pair i i
    rw [h] at t
    norm_num [dot] at t
  have makes (i : I) (good : ∀ j, j ≠ i → dot (u i) (u j) < dot (u i) (u i)) :
      stable v i := by
    let d := dot (u i) (u i)
    have hd : 0 < d := dot_pos _ (nz i)
    let q := G + d⁻¹ • u i
    have qg : q - G = d⁻¹ • u i := add_sub_cancel_left _ _
    have one : dot (u i) (q-G) = 1 := by rw [qg, dot_scale]; exact inv_mul_cancel₀ hd.ne'
    refine ⟨q, B (1,q), (forward 1 q).1, (forward 1 q).2, ?_, ?_, ?_⟩
    · linarith [eval i q]
    · intro j hj
      have z : dot (u j) (q-G) < 1 := by
        rw [qg, dot_scale, dot_comm (u j), inv_mul_lt_iff₀ hd, mul_one]
        exact good j hj
      linarith [eval j q]
    · intro j hj
      change dot (q-G) (v j - q) = 0
      rw [qg, dot_comm, dot_scale, dot_comm,
          show v j - q = (v j - G) - (q-G) by abel, dot_sub, pair, one, if_neg (Ne.symm hj)]
      ring
  refine ⟨u, ?_, nz, ?_⟩
  · funext k
    simp only [Finset.sum_apply, u, ← mul_sum, (forward 0 (unit k)).1, mul_zero, Pi.zero_apply]
  · intro i h
    have no : ¬ ∀ j, j ≠ i → dot (u i) (u j) < dot (u i) (u i) :=
      fun g => h (unique i (makes i g))
    push Not at no
    obtain ⟨j, hj, he⟩ := no
    have ne : u i ≠ u j := by
      intro eq
      have t := pair i i
      rw [eq, pair, if_neg hj, if_pos rfl] at t
      norm_num at t
    exact ⟨j, he, larger _ _ ne he⟩

end
end SimplexNine
