import Matrix
namespace SimplexNine
open Finset
noncomputable section

abbrev V := Fin 9 → ℝ
abbrev I := Fin 10
abbrev Parents (n : ℕ) := Fin n → Fin (n+1)
def dot (u v : V) := ∑ k, u k * v k
def Edge (u v : V) := dot u u ≤ dot u v

def pick (k : I) (j : Fin 9) : ℤ :=
  Fin.cases (-1) (fun i => if i = j then 1 else 0) k

def half (p : Parents 9) (w : Fin 9 → ℕ) (i j : Fin 9) : ℤ :=
  w i * ((if i = j then 1 else 0) - pick (p i) j)

def form (p : Parents 9) (w : Fin 9 → ℕ) : Mat 9 :=
  fun i j => half p w i j + half p w j i

lemma pick_eval (x : I → ℝ) (s : ∑ i, x i = 0) (k : I) :
    (∑ j : Fin 9, (pick k j : ℝ) * x j.succ) = x k := by
  cases k using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ] at s
    simp [pick]
    linarith
  | succ i => simp [pick]

lemma half_eval (p : Parents 9) (w : Fin 9 → ℕ) (x : I → ℝ)
    (s : ∑ i, x i = 0) :
    energy (half p w) (fun i => x i.succ) =
      ∑ i : Fin 9, (w i : ℝ) * (x i.succ * x i.succ - x i.succ * x (p i)) := by
  apply sum_congr rfl
  intro i _
  rw [← pick_eval x s (p i)]
  have he (j : Fin 9) : (half p w i j : ℝ) * x i.succ * x j.succ =
      w i * x i.succ * ((if i = j then x j.succ else 0) - (pick (p i) j : ℝ) * x j.succ) := by
    unfold half
    split <;> push_cast <;> ring
  simp_rw [he, ← mul_sum, sum_sub_distrib]
  simp
  ring

lemma total_eval (p : Parents 9) (w : Fin 9 → ℕ) (v : I → V)
    (s : ∑ i, v i = 0) :
    (∑ k, energy (form p w) (fun i => v i.succ k)) =
      2 * ∑ i : Fin 9, (w i : ℝ) * (dot (v i.succ) (v i.succ) - dot (v i.succ) (v (p i))) := by
  have E (k : Fin 9) : energy (form p w) (fun i => v i.succ k) =
      2 * energy (half p w) (fun i => v i.succ k) := by
    simp only [energy, form, Int.cast_add, add_mul, sum_add_distrib, two_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have S (k : Fin 9) : ∑ i, v i k = 0 := by
    simpa [Finset.sum_apply] using congrFun s k
  simp_rw [E, half_eval p w (fun i => v i _) (S _)]
  rw [← mul_sum, sum_comm]
  simp only [dot, ← mul_sum, sum_sub_distrib]

lemma obstruct (p : Parents 9) (w : Fin 9 → ℕ) (ok : pivots (form p w) = true)
    (v : I → V) (s : ∑ i, v i = 0) (nz : ∀ i, v i ≠ 0)
    (edges : ∀ i : Fin 9, Edge (v i.succ) (v (p i))) : False := by
  have sym (i j) : form p w i j = form p w j i := add_comm _ _
  have ep (k : Fin 9) (h : (fun i : Fin 9 => v i.succ k) ≠ 0) :=
    energy_pos (form p w) sym ok _ h
  have hpos : 0 < ∑ k, energy (form p w) (fun i => v i.succ k) := by
    apply sum_pos'
    · intro k _
      by_cases h : (fun i : Fin 9 => v i.succ k) = 0
      · rw [h]; simp [energy]
      · exact (ep k h).le
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp (nz (Fin.succ (0 : Fin 9)))
      exact ⟨k, mem_univ _, ep k (fun h => hk (congrFun h 0))⟩
  rw [total_eval p w v s] at hpos
  refine (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2)
    (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr (edges i))))) hpos
end
end SimplexNine
