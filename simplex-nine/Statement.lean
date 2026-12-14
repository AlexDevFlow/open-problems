import Mathlib
/-!
Left to Solve — monostable-homogeneous-simplex-dimension-nine
The facet indexed by i omits vertex i. Positive barycentric coordinates
on all nine remaining vertices express relative interior. Orthogonality to
every vertex difference from q expresses projection onto the affine hull.
-/
namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine
open Finset
noncomputable section

abbrev Point := Fin 9 → ℝ
abbrev Vertices := Fin 10 → Point

def centroid (v : Vertices) : Point := (10 : ℝ)⁻¹ • ∑ i, v i

def stable (v : Vertices) (i : Fin 10) : Prop :=
  ∃ (q : Point) (c : Fin 10 → ℝ),
    (∑ j, c j) = 1 ∧ (∑ j, c j • v j) = q ∧ c i = 0 ∧
    (∀ j, j ≠ i → 0 < c j) ∧
    ∀ j, j ≠ i → ∑ k, (q k - centroid v k) * (v j k - q k) = 0

def monostableExists : Prop :=
  ∃ v : Vertices, AffineIndependent ℝ v ∧ ∃! i, stable v i

end
end OMA.Physics.monostable_homogeneous_simplex_dimension_nine
