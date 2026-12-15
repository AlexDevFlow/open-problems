import Regular
namespace Heptagon
open Real Finset
noncomputable section

def turn (θ : I → ℝ) (i : I) := θ (i+1) + if i=6 then 2*π else 0

theorem same_order {θ φ : I → ℝ} (a : StrictMono θ) (b : StrictMono φ)
    (u : ∀ i j, |θ j-θ i| < 2*π) (v : ∀ i j, |φ j-φ i| < 2*π) : follows θ φ := by
  intro i j
  rcases lt_trichotomy i j with ij|ij|ij
  · exact Or.inl ⟨sub_pos.mpr (a ij), (abs_lt.mp (u i j)).2,
                  sub_pos.mpr (b ij), (abs_lt.mp (v i j)).2⟩
  · exact Or.inr (Or.inr (by simp [ij]))
  · right; left
    rw [neg_sub,neg_sub]
    exact ⟨sub_pos.mpr (a ij), (abs_lt.mp (u j i)).2,
           sub_pos.mpr (b ij), (abs_lt.mp (v j i)).2⟩

theorem turn_order {θ : I → ℝ} (a : StrictMono θ) (u : ∀ i j, |θ j-θ i| < 2*π) :
    follows θ (turn θ) := by
  have aux {i j : I} (h : i < j) : 0 < turn θ j - turn θ i ∧ turn θ j - turn θ i < 2*π := by
    have hi : i ≠ 6 := (by decide : ∀ i j : Fin 7, i < j → i ≠ 6) i j h
    unfold turn
    rw [if_neg hi]
    by_cases hj : j=6
    · rw [if_pos hj,hj,show (6:I)+1=0 by decide]
      have hp := a (show (0:I) < i+1 from (by decide : ∀ i : Fin 7, i ≠ 6 → 0 < i + 1) i hi)
      constructor <;> linarith [(abs_lt.mp (u 0 (i+1))).2]
    · rw [if_neg hj]
      have hp := a (show i+1 < j+1 from (by decide : ∀ i j : Fin 7, i < j → j ≠ 6 → i + 1 < j + 1) i j h hj)
      constructor <;> linarith [(abs_lt.mp (u (i+1) (j+1))).2]
  apply same_order a (fun i j h => sub_pos.mp (aux h).1) u
  intro i j
  rcases lt_trichotomy i j with ij|ij|ij
  · rw [abs_of_pos (aux ij).1]; exact (aux ij).2
  · simp [ij,pi_pos]
  · rw [abs_sub_comm,abs_of_pos (aux ij).1]; exact (aux ij).2

theorem turn_reindex (θ : I → ℝ) (i j : I) :
    cos (turn θ j - turn θ i) = cos (θ (j+1) - θ (i+1)) := by
  unfold turn
  by_cases hi : i=6 <;> by_cases hj : j=6 <;> simp only [hi,hj,ite_true,ite_false,add_zero]
  all_goals first
    | rw [add_sub_add_right_eq_sub]
    | rw [add_sub_right_comm,cos_add_two_pi]
    | rw [← sub_sub,cos_sub_two_pi]

theorem turn_cost (θ m : I → ℝ) (strict : StrictMono θ) (u : ∀ i j, |θ j-θ i| < 2*π)
    (b : ℝ) :
    cost (corrected b (turn θ)) m = cost (corrected b θ) (fun i => m (i-1)) := by
  have rc (i j : I) : chord (turn θ j - turn θ i) = chord (θ (j+1) - θ (i+1)) := by
    have sq := chord_sq (turn θ j-turn θ i)
    rw [turn_reindex, ← chord_sq] at sq
    by_cases h : i=j
    · simp [h]
    have hn : θ (j+1) - θ (i+1) ≠ 0 :=
      sub_ne_zero.mpr (strict.injective.ne (by simpa using Ne.symm h))
    have p := chord_pos hn (u (i+1) (j+1))
    have p' : 0 < chord (turn θ j - turn θ i) := by
      rcases turn_order strict u i j with ⟨_,_,a,c⟩|⟨_,_,a,c⟩|⟨e,_⟩
      · exact chord_pos a.ne' (by rwa [abs_of_pos a])
      · exact chord_pos (by linarith) (by rwa [abs_of_neg (by linarith)])
      · exact False.elim (h (strict.injective (sub_eq_zero.mp e).symm))
    nlinarith
  let f (i j : I) := m (i-1) * m (j-1) * corrected b θ i j
  have e (i j : I) : m i*m j*corrected b (turn θ) i j = f (i+1) (j+1) := by
    simp only [f, add_sub_cancel_right, corrected, potential, kin, rc, turn_reindex]
  unfold cost
  simp only [e]
  have sum_shift (g : I → ℝ) : ∑ i, g (i+1) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight (1:I)) g
  simp_rw [sum_shift (f (_+1))]
  exact sum_shift (fun i => ∑ j, f i j)

theorem cyclic_result {m θ : I → ℝ}
    (mass : ∀ i, m (i+1) = m i) (gap : ∃ s, ∀ i, turn θ i = θ i+s) :
    (∀ i, m i = m 0) ∧ (∀ i, θ i = θ 0 + reg i) := by
  obtain ⟨s,hs⟩ := gap
  have step (i : I) : θ (i+1) + (if i=6 then 2*π else 0) = θ i + s := hs i
  have h0 : θ 1 = θ 0 + s := by have e := step 0; rw [if_neg (by decide), add_zero] at e; exact e
  have h1 : θ 2 = θ 1 + s := by have e := step 1; rw [if_neg (by decide), add_zero] at e; exact e
  have h2 : θ 3 = θ 2 + s := by have e := step 2; rw [if_neg (by decide), add_zero] at e; exact e
  have h3 : θ 4 = θ 3 + s := by have e := step 3; rw [if_neg (by decide), add_zero] at e; exact e
  have h4 : θ 5 = θ 4 + s := by have e := step 4; rw [if_neg (by decide), add_zero] at e; exact e
  have h5 : θ 6 = θ 5 + s := by have e := step 5; rw [if_neg (by decide), add_zero] at e; exact e
  have h6 : θ 0 + 2*π = θ 6 + s := by exact step 6
  constructor
  · intro i
    fin_cases i
    · rfl
    · exact mass 0
    · exact (mass 1).trans (mass 0)
    · exact (mass 2).trans ((mass 1).trans (mass 0))
    · exact (mass 3).trans ((mass 2).trans ((mass 1).trans (mass 0)))
    · exact (mass 4).trans ((mass 3).trans ((mass 2).trans ((mass 1).trans (mass 0))))
    · exact (mass 5).trans ((mass 4).trans ((mass 3).trans ((mass 2).trans ((mass 1).trans (mass 0)))))
  · intro i
    fin_cases i <;> norm_num [reg] <;> linarith!
end
end Heptagon
