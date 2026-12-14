import Geometry
import Cases

namespace OMA.Physics.monostable_homogeneous_simplex_dimension_nine
open SimplexNine

theorem another (v : Vertices) (hi : AffineIndependent ℝ v) (r : Fin 10) :
    ∃ i, stable v i ∧ i ≠ r := by
  by_contra h
  have unique : ∀ i, stable v i → i = r :=
    fun i hs => Classical.byContradiction fun hn => h ⟨i, hs, hn⟩
  obtain ⟨u, hu⟩ := reduction v hi r unique
  exact impossible u (fun _ => r) hu (by intro i j _; apply Fin.ext; omega) (fun i => i.elim0)

theorem atLeastTwo (v : Vertices) (hi : AffineIndependent ℝ v) :
    ∃ i j, i ≠ j ∧ stable v i ∧ stable v j := by
  obtain ⟨i, hi', _⟩ := another v hi 0
  obtain ⟨j, hj, hji⟩ := another v hi i
  exact ⟨j, i, hji, hj, hi'⟩

theorem main : ¬ monostableExists := by
  rintro ⟨v, hi, r, _, unique⟩
  obtain ⟨i, j, hne, h1, h2⟩ := atLeastTwo v hi
  exact hne ((unique i h1).trans (unique j h2).symm)

end OMA.Physics.monostable_homogeneous_simplex_dimension_nine

#print axioms OMA.Physics.monostable_homogeneous_simplex_dimension_nine.main
