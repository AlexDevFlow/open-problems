import Mathlib

/-! Exact quadratic certificates for the ten-normal obstruction.
The only computation in the proof is reduction by the Lean kernel. -/
namespace SimplexNine
open Finset
noncomputable section

abbrev Mat (n : ℕ) := Fin n → Fin n → ℤ

def energy {n : ℕ} (a : Mat n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (a i j : ℝ) * x i * x j

def cut {n : ℕ} (a : Mat (n+1)) : Mat n :=
  fun i j => a 0 0 * a i.succ j.succ - a i.succ 0 * a 0 j.succ

def pivots : {n : ℕ} → Mat n → Bool
  | 0, _ => true
  | _+1, a => decide (0 < a 0 0) && pivots (cut a)

theorem split_energy {n : ℕ} (a : Mat (n+1)) (sym : ∀ i j, a i j = a j i)
    (x : Fin (n+1) → ℝ) :
    (a 0 0 : ℝ) * energy a x =
      ((a 0 0 : ℝ) * x 0 + ∑ j : Fin n, (a 0 j.succ : ℝ) * x j.succ)^2 +
      energy (cut a) (fun i => x i.succ) := by
  let y : Fin n → ℝ := fun i => x i.succ
  let b : Mat n := fun i j => a i.succ j.succ
  let s := ∑ j : Fin n, (a 0 j.succ : ℝ) * x j.succ
  have ea : energy a x = a 0 0 * x 0 * x 0 + x 0 * s + s * x 0 + energy b y := by
    have e0 : (∑ j : Fin n, (a 0 j.succ : ℝ) * x 0 * x j.succ) = x 0 * s := by
      unfold s
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have e1 : (∑ i : Fin n, (a i.succ 0 : ℝ) * x i.succ * x 0) = s * x 0 := by
      unfold s
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by rw [sym i.succ 0]
    simp only [energy, Fin.sum_univ_succ (n := n), sum_add_distrib, e0, e1, y, b]
    ring
  have eb : energy (cut a) y = (a 0 0 : ℝ) * energy b y - s * s := by
    simp only [energy, cut, Int.cast_sub, Int.cast_mul, s, b, y, sum_mul, mul_sum,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sym i.succ 0]
    ring
  change _ = ((a 0 0 : ℝ) * x 0 + s)^2 + energy (cut a) y
  rw [ea, eb]
  ring

theorem energy_pos {n : ℕ} (a : Mat n) (sym : ∀ i j, a i j = a j i)
    (ok : pivots a = true) (x : Fin n → ℝ) (nz : x ≠ 0) : 0 < energy a x := by
  induction n with
  | zero => exact (nz (funext fun i => i.elim0)).elim
  | succ n ih =>
    simp only [pivots, Bool.and_eq_true, decide_eq_true_eq] at ok
    have d : 0 < (a 0 0 : ℝ) := by exact_mod_cast ok.1
    apply pos_of_mul_pos_right _ d.le
    rw [split_energy a sym]
    by_cases h : (fun i : Fin n => x i.succ) = 0
    · have h0 : x 0 ≠ 0 := by
        intro e
        apply nz
        funext i
        cases i using Fin.cases with
        | zero => exact e
        | succ j => exact congrFun h j
      have hh (i : Fin n) : x i.succ = 0 := congrFun h i
      simpa [energy, hh] using sq_pos_of_ne_zero (mul_ne_zero d.ne' h0)
    · apply add_pos_of_nonneg_of_pos (sq_nonneg _)
      refine ih (cut a) ?_ ok.2 _ h
      intro i j
      unfold cut
      rw [sym i.succ j.succ, sym i.succ 0, sym j.succ 0, mul_comm (a 0 i.succ)]

end
end SimplexNine
