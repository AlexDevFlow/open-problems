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

namespace SimplexNine
open Finset
noncomputable section

structure Bad (v : I → V) (r : I) : Prop where
  total : ∑ i, v i = 0
  nz : ∀ i, v i ≠ 0
  parent : ∀ i, i ≠ r → ∃ j, Edge (v i) (v j) ∧ dot (v i) (v i) < dot (v j) (v j)

def Blocks {n : ℕ} (p : Parents n) : Prop :=
  ∀ (v : I → V) (e : Fin (n+1) → I), Bad v (e 0) → Function.Injective e →
    (∀ i, Edge (v (e i.succ)) (v (e (p i)))) → False

def decode (n d : ℕ) : Parents n :=
  fun i => ⟨d / 10^i.val % 10 % (n+1), Nat.mod_lt _ (by omega)⟩

def weights (w : ℕ) (i : Fin 9) := w / 100^i.val % 100

theorem leaf (d w : ℕ) (ok : pivots (form (decode 9 d) (weights w)) = true) :
    Blocks (decode 9 d) := by
  intro v e b inj h
  have bij : Function.Bijective e := (Finite.injective_iff_bijective).mp inj
  apply obstruct _ _ ok (v ∘ e) _ (fun i => b.nz (e i)) h
  exact ((Equiv.ofBijective e bij).sum_comp v).trans b.total

def extend {n : ℕ} (p : Parents n) (k : Fin (n+1)) : Parents (n+1) :=
  Fin.lastCases k.castSucc (fun i => (p i).castSucc)

theorem grow {n : ℕ} (p : Parents n) (small : n < 9)
    (all : ∀ k, Blocks (extend p k)) : Blocks p := by
  intro v e b inj edges
  classical
  let s := univ.filter (fun i => i ∉ Set.range e)
  have ex : s.Nonempty := by
    by_contra h
    have sur : Function.Surjective e := by
      intro i
      by_contra hn
      exact h ⟨i, mem_filter.mpr ⟨mem_univ _, hn⟩⟩
    have := Fintype.card_le_of_surjective e sur
    simp [I] at this
    omega
  obtain ⟨x, hx, mx⟩ := s.exists_max_image (fun i => dot (v i) (v i)) ex
  have outside : x ∉ Set.range e := (mem_filter.mp hx).2
  obtain ⟨y, edge, lt⟩ := b.parent x (fun eq => outside ⟨0, eq.symm⟩)
  have inside : y ∈ Set.range e := by
    by_contra hy
    exact (mx y (mem_filter.mpr ⟨mem_univ _, hy⟩)).not_gt lt
  obtain ⟨k, rfl⟩ := inside
  let f : Fin (n+2) → I := Fin.lastCases x e
  have fc (i : Fin (n+1)) : f i.castSucc = e i := by simp [f]
  have fl : f (Fin.last (n+1)) = x := by simp [f]
  have fz : f 0 = e 0 := fc 0
  apply all k v f (fz.symm ▸ b : Bad v (f 0))
  · intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact fun _ => rfl
    · intro he; rw [fc] at he; exact (outside ⟨_, (he.symm.trans fl)⟩).elim
    · intro he; rw [fc] at he; exact (outside ⟨_, he.trans fl⟩).elim
    · simp only [fc, inj.eq_iff, Fin.castSucc_inj]; exact id
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [extend, Fin.succ_last, fl, fc] using edge
    | cast j => simpa [extend, ← Fin.castSucc_succ, fc] using edges j

def liftPerm {n : ℕ} (f : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.cases 0 (fun i => (f i).succ)

theorem relabel {n : ℕ} {p q : Parents n} (f g : Fin n → Fin n)
    (check : ∀ i, g (f i) = i ∧ liftPerm f (q i) = p (f i))
    (h : Blocks q) : Blocks p := by
  intro v e b inj edges
  classical
  have fi : Function.Injective f := Function.LeftInverse.injective (g := g) (fun i => (check i).1)
  have li : Function.Injective (liftPerm f) := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [liftPerm, fi.eq_iff, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
  apply h v (e ∘ liftPerm f) (by simpa [liftPerm] using b) (inj.comp li)
  intro i
  change Edge (v (e (liftPerm f i.succ))) (v (e (liftPerm f (q i))))
  rw [(check i).2]
  simpa [liftPerm] using edges (f i)

def digits {n : ℕ} (d : ℕ) (i : Fin n) : Fin n :=
  ⟨d / 10^i.val % 10 % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem step {n : ℕ} {p : Parents n} (k : Fin (n+1)) (a b : ℕ)
    {q : Parents (n+1)} (h : Blocks q)
    (check : ∀ i, digits b (digits a i) = i ∧
      liftPerm (digits a) (q i) = extend p k (digits a i)) :
    Blocks (extend p k) := relabel _ _ check h

theorem each {n : ℕ} {P : Fin (n+1) → Prop} (h : P 0)
    (t : ∀ j : Fin n, P j.succ) : ∀ i, P i := Fin.cases h t
theorem empty {P : Fin 0 → Prop} : ∀ i, P i := fun i => i.elim0

end
end SimplexNine

namespace SimplexNine
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem t0 : Blocks (decode 9 0) :=
  leaf 0 20202020305020301 (by decide +kernel)
theorem t1 : Blocks (decode 9 100000000) :=
  leaf 100000000 30303030304090203 (by decide +kernel)
theorem t2 : Blocks (decode 9 110000000) :=
  leaf 110000000 10303010101010102 (by decide +kernel)
theorem t3 : Blocks (decode 9 210000000) :=
  leaf 210000000 10303010101010102 (by decide +kernel)
theorem t4 : Blocks (decode 9 810000000) :=
  leaf 810000000 10303010101010102 (by decide +kernel)
theorem t5 : Blocks (decode 9 111000000) :=
  leaf 111000000 10303010101010102 (by decide +kernel)
theorem t6 : Blocks (decode 9 211000000) :=
  leaf 211000000 10303010101010102 (by decide +kernel)
theorem t7 : Blocks (decode 9 711000000) :=
  leaf 711000000 10303010101010102 (by decide +kernel)
theorem t8 : Blocks (decode 9 321000000) :=
  leaf 321000000 10303010101010102 (by decide +kernel)
theorem t9 : Blocks (decode 9 721000000) :=
  leaf 721000000 10303010101010102 (by decide +kernel)
theorem t10 : Blocks (decode 9 771000000) :=
  leaf 771000000 10303010101010102 (by decide +kernel)
theorem t11 : Blocks (decode 9 871000000) :=
  leaf 871000000 10303010101010102 (by decide +kernel)
theorem t12 : Blocks (decode 9 111100000) :=
  leaf 111100000 10303010101010102 (by decide +kernel)
theorem t13 : Blocks (decode 9 211100000) :=
  leaf 211100000 10303010101010102 (by decide +kernel)
theorem t14 : Blocks (decode 9 611100000) :=
  leaf 611100000 10303010101010102 (by decide +kernel)
theorem t15 : Blocks (decode 9 221100000) :=
  leaf 221100000 20204030401010202 (by decide +kernel)
theorem t16 : Blocks (decode 9 321100000) :=
  leaf 321100000 10303010101010102 (by decide +kernel)
theorem t17 : Blocks (decode 9 621100000) :=
  leaf 621100000 10303010101010102 (by decide +kernel)
theorem t18 : Blocks (decode 9 661100000) :=
  leaf 661100000 20204040101010102 (by decide +kernel)
theorem t19 : Blocks (decode 9 761100000) :=
  leaf 761100000 20204040101010102 (by decide +kernel)
theorem t20 : Blocks (decode 9 861100000) :=
  leaf 861100000 20204040101010102 (by decide +kernel)
theorem t21 : Blocks (decode 9 622100000) :=
  leaf 622100000 10102020101010101 (by decide +kernel)
theorem t22 : Blocks (decode 9 432100000) :=
  leaf 432100000 10303010101010102 (by decide +kernel)
theorem t23 : Blocks (decode 9 632100000) :=
  leaf 632100000 10303010101010102 (by decide +kernel)
theorem t24 : Blocks (decode 9 662100000) :=
  leaf 662100000 20204040101010102 (by decide +kernel)
theorem t25 : Blocks (decode 9 762100000) :=
  leaf 762100000 10102020101010101 (by decide +kernel)
theorem t26 : Blocks (decode 9 862100000) :=
  leaf 862100000 20204040101010102 (by decide +kernel)
theorem t27 : Blocks (decode 9 666100000) :=
  leaf 666100000 20204040101010102 (by decide +kernel)
theorem t28 : Blocks (decode 9 766100000) :=
  leaf 766100000 20204040101010102 (by decide +kernel)
theorem t29 : Blocks (decode 9 776100000) :=
  leaf 776100000 20204040101010102 (by decide +kernel)
theorem t30 : Blocks (decode 9 876100000) :=
  leaf 876100000 20304040101010102 (by decide +kernel)
theorem t31 : Blocks (decode 9 111110000) :=
  leaf 111110000 10303010101010102 (by decide +kernel)
theorem t32 : Blocks (decode 9 211110000) :=
  leaf 211110000 10303010101010102 (by decide +kernel)
theorem t33 : Blocks (decode 9 511110000) :=
  leaf 511110000 20202020501010102 (by decide +kernel)
theorem t34 : Blocks (decode 9 221110000) :=
  leaf 221110000 10101010101010101 (by decide +kernel)
theorem t35 : Blocks (decode 9 321110000) :=
  leaf 321110000 10303010101010102 (by decide +kernel)
theorem t36 : Blocks (decode 9 521110000) :=
  leaf 521110000 20202020501010102 (by decide +kernel)
theorem t37 : Blocks (decode 9 821110000) :=
  leaf 821110000 10303010101010102 (by decide +kernel)
theorem t38 : Blocks (decode 9 551110000) :=
  leaf 551110000 20203030501010102 (by decide +kernel)
theorem t39 : Blocks (decode 9 651110000) :=
  leaf 651110000 20203030501010102 (by decide +kernel)
theorem t40 : Blocks (decode 9 851110000) :=
  leaf 851110000 20203030501010102 (by decide +kernel)
theorem t41 : Blocks (decode 9 322110000) :=
  leaf 322110000 20204030401010202 (by decide +kernel)
theorem t42 : Blocks (decode 9 522110000) :=
  leaf 522110000 20204030401010202 (by decide +kernel)
theorem t43 : Blocks (decode 9 432110000) :=
  leaf 432110000 10303010101010102 (by decide +kernel)
theorem t44 : Blocks (decode 9 532110000) :=
  leaf 532110000 20203030501010102 (by decide +kernel)
theorem t45 : Blocks (decode 9 552110000) :=
  leaf 552110000 20203030501010102 (by decide +kernel)
theorem t46 : Blocks (decode 9 652110000) :=
  leaf 652110000 20203030501010102 (by decide +kernel)
theorem t47 : Blocks (decode 9 752110000) :=
  leaf 752110000 20204030401010202 (by decide +kernel)
theorem t48 : Blocks (decode 9 852110000) :=
  leaf 852110000 20203030501010102 (by decide +kernel)
theorem t49 : Blocks (decode 9 555110000) :=
  leaf 555110000 20203030501010102 (by decide +kernel)
theorem t50 : Blocks (decode 9 655110000) :=
  leaf 655110000 20203030501010102 (by decide +kernel)
theorem t51 : Blocks (decode 9 755110000) :=
  leaf 755110000 20203030501010102 (by decide +kernel)
theorem t52 : Blocks (decode 9 765110000) :=
  leaf 765110000 20203030501010102 (by decide +kernel)
theorem t53 : Blocks (decode 9 775110000) :=
  leaf 775110000 20203030501010102 (by decide +kernel)
theorem t54 : Blocks (decode 9 875110000) :=
  leaf 875110000 20405010501010102 (by decide +kernel)
theorem t55 : Blocks (decode 9 532210000) :=
  leaf 532210000 20204030401010202 (by decide +kernel)
theorem t56 : Blocks (decode 9 552210000) :=
  leaf 552210000 20204030401010202 (by decide +kernel)
theorem t57 : Blocks (decode 9 852210000) :=
  leaf 852210000 20204030401010202 (by decide +kernel)
theorem t58 : Blocks (decode 9 543210000) :=
  leaf 543210000 20203030501010102 (by decide +kernel)
theorem t59 : Blocks (decode 9 553210000) :=
  leaf 553210000 20203030501010102 (by decide +kernel)
theorem t60 : Blocks (decode 9 653210000) :=
  leaf 653210000 20204030401010202 (by decide +kernel)
theorem t61 : Blocks (decode 9 853210000) :=
  leaf 853210000 20203030501010102 (by decide +kernel)
theorem t62 : Blocks (decode 9 555210000) :=
  leaf 555210000 20203030501010102 (by decide +kernel)
theorem t63 : Blocks (decode 9 655210000) :=
  leaf 655210000 20204030401010202 (by decide +kernel)
theorem t64 : Blocks (decode 9 755210000) :=
  leaf 755210000 20203030501010102 (by decide +kernel)
theorem t65 : Blocks (decode 9 765210000) :=
  leaf 765210000 20204030401010202 (by decide +kernel)
theorem t66 : Blocks (decode 9 775210000) :=
  leaf 775210000 20203030501010102 (by decide +kernel)
theorem t67 : Blocks (decode 9 875210000) :=
  leaf 875210000 20405010501010102 (by decide +kernel)
theorem t68 : Blocks (decode 9 555510000) :=
  leaf 555510000 20202020501010102 (by decide +kernel)
theorem t69 : Blocks (decode 9 655510000) :=
  leaf 655510000 20203030501010102 (by decide +kernel)
theorem t70 : Blocks (decode 9 665510000) :=
  leaf 665510000 20202060501010102 (by decide +kernel)
theorem t71 : Blocks (decode 9 765510000) :=
  leaf 765510000 20203030501010102 (by decide +kernel)
theorem t72 : Blocks (decode 9 865510000) :=
  leaf 865510000 20302050501010102 (by decide +kernel)
theorem t73 : Blocks (decode 9 666510000) :=
  leaf 666510000 20202060501010102 (by decide +kernel)
theorem t74 : Blocks (decode 9 766510000) :=
  leaf 766510000 20204060501010102 (by decide +kernel)
theorem t75 : Blocks (decode 9 776510000) :=
  leaf 776510000 20205060501010102 (by decide +kernel)
theorem t76 : Blocks (decode 9 876510000) :=
  leaf 876510000 20405060501010102 (by decide +kernel)
theorem t77 : Blocks (decode 9 111111000) :=
  leaf 111111000 10303010101010102 (by decide +kernel)
theorem t78 : Blocks (decode 9 211111000) :=
  leaf 211111000 10303010101010102 (by decide +kernel)
theorem t79 : Blocks (decode 9 411111000) :=
  leaf 411111000 20202020207010102 (by decide +kernel)
theorem t80 : Blocks (decode 9 221111000) :=
  leaf 221111000 10303010101010102 (by decide +kernel)
theorem t81 : Blocks (decode 9 321111000) :=
  leaf 321111000 10303010101010102 (by decide +kernel)
theorem t82 : Blocks (decode 9 421111000) :=
  leaf 421111000 20203030501010102 (by decide +kernel)
theorem t83 : Blocks (decode 9 821111000) :=
  leaf 821111000 10303010101010102 (by decide +kernel)
theorem t84 : Blocks (decode 9 441111000) :=
  leaf 441111000 20202020207010102 (by decide +kernel)
theorem t85 : Blocks (decode 9 541111000) :=
  leaf 541111000 20202020207010102 (by decide +kernel)
theorem t86 : Blocks (decode 9 841111000) :=
  leaf 841111000 20202020207010102 (by decide +kernel)
theorem t87 : Blocks (decode 9 222111000) :=
  leaf 222111000 10101010101010101 (by decide +kernel)
theorem t88 : Blocks (decode 9 322111000) :=
  leaf 322111000 20204030401010202 (by decide +kernel)
theorem t89 : Blocks (decode 9 422111000) :=
  leaf 422111000 20202020203010202 (by decide +kernel)
theorem t90 : Blocks (decode 9 432111000) :=
  leaf 432111000 20203030501010102 (by decide +kernel)
theorem t91 : Blocks (decode 9 732111000) :=
  leaf 732111000 10303010101010102 (by decide +kernel)
theorem t92 : Blocks (decode 9 442111000) :=
  leaf 442111000 20202020207010102 (by decide +kernel)
theorem t93 : Blocks (decode 9 542111000) :=
  leaf 542111000 20202020207010102 (by decide +kernel)
theorem t94 : Blocks (decode 9 742111000) :=
  leaf 742111000 20202020306010202 (by decide +kernel)
theorem t95 : Blocks (decode 9 842111000) :=
  leaf 842111000 20202020207010102 (by decide +kernel)
theorem t96 : Blocks (decode 9 444111000) :=
  leaf 444111000 20202020207010102 (by decide +kernel)
theorem t97 : Blocks (decode 9 544111000) :=
  leaf 544111000 20202020207010102 (by decide +kernel)
theorem t98 : Blocks (decode 9 744111000) :=
  leaf 744111000 20202020207010102 (by decide +kernel)
theorem t99 : Blocks (decode 9 654111000) :=
  leaf 654111000 20202020207010102 (by decide +kernel)
theorem t100 : Blocks (decode 9 754111000) :=
  leaf 754111000 20202020207010102 (by decide +kernel)
theorem t101 : Blocks (decode 9 774111000) :=
  leaf 774111000 20204040106010102 (by decide +kernel)
theorem t102 : Blocks (decode 9 874111000) :=
  leaf 874111000 20204040106010102 (by decide +kernel)
theorem t103 : Blocks (decode 9 422211000) :=
  leaf 422211000 10102020101010101 (by decide +kernel)
theorem t104 : Blocks (decode 9 332211000) :=
  leaf 332211000 10101010101010101 (by decide +kernel)
theorem t105 : Blocks (decode 9 432211000) :=
  leaf 432211000 20202020306010202 (by decide +kernel)
theorem t106 : Blocks (decode 9 442211000) :=
  leaf 442211000 20202020306010202 (by decide +kernel)
theorem t107 : Blocks (decode 9 542211000) :=
  leaf 542211000 20202020306010202 (by decide +kernel)
theorem t108 : Blocks (decode 9 642211000) :=
  leaf 642211000 20202040305010202 (by decide +kernel)
theorem t109 : Blocks (decode 9 842211000) :=
  leaf 842211000 20202020306010202 (by decide +kernel)
theorem t110 : Blocks (decode 9 443211000) :=
  leaf 443211000 20202020306010202 (by decide +kernel)
theorem t111 : Blocks (decode 9 543211000) :=
  leaf 543211000 20202020306010202 (by decide +kernel)
theorem t112 : Blocks (decode 9 643211000) :=
  leaf 643211000 20202040305010202 (by decide +kernel)
theorem t113 : Blocks (decode 9 843211000) :=
  leaf 843211000 20202020306010202 (by decide +kernel)
theorem t114 : Blocks (decode 9 444211000) :=
  leaf 444211000 20202020207010102 (by decide +kernel)
theorem t115 : Blocks (decode 9 544211000) :=
  leaf 544211000 20202020207010102 (by decide +kernel)
theorem t116 : Blocks (decode 9 644211000) :=
  leaf 644211000 20202020306010202 (by decide +kernel)
theorem t117 : Blocks (decode 9 744211000) :=
  leaf 744211000 20202020207010102 (by decide +kernel)
theorem t118 : Blocks (decode 9 654211000) :=
  leaf 654211000 20202020306010202 (by decide +kernel)
theorem t119 : Blocks (decode 9 754211000) :=
  leaf 754211000 20202020207010102 (by decide +kernel)
theorem t120 : Blocks (decode 9 764211000) :=
  leaf 764211000 20206020205010202 (by decide +kernel)
theorem t121 : Blocks (decode 9 774211000) :=
  leaf 774211000 20205010104010102 (by decide +kernel)
theorem t122 : Blocks (decode 9 874211000) :=
  leaf 874211000 20405010104010102 (by decide +kernel)
theorem t123 : Blocks (decode 9 444411000) :=
  leaf 444411000 20202020207010102 (by decide +kernel)
theorem t124 : Blocks (decode 9 544411000) :=
  leaf 544411000 20202020207010102 (by decide +kernel)
theorem t125 : Blocks (decode 9 644411000) :=
  leaf 644411000 20202020207010102 (by decide +kernel)
theorem t126 : Blocks (decode 9 554411000) :=
  leaf 554411000 20202060305010102 (by decide +kernel)
theorem t127 : Blocks (decode 9 654411000) :=
  leaf 654411000 20202020207010102 (by decide +kernel)
theorem t128 : Blocks (decode 9 664411000) :=
  leaf 664411000 20202060305010102 (by decide +kernel)
theorem t129 : Blocks (decode 9 764411000) :=
  leaf 764411000 20204040106010102 (by decide +kernel)
theorem t130 : Blocks (decode 9 864411000) :=
  leaf 864411000 20402060106010102 (by decide +kernel)
theorem t131 : Blocks (decode 9 655411000) :=
  leaf 655411000 20202060305010102 (by decide +kernel)
theorem t132 : Blocks (decode 9 665411000) :=
  leaf 665411000 20202060305010102 (by decide +kernel)
theorem t133 : Blocks (decode 9 765411000) :=
  leaf 765411000 20202060305010102 (by decide +kernel)
theorem t134 : Blocks (decode 9 865411000) :=
  leaf 865411000 20202060305010102 (by decide +kernel)
theorem t135 : Blocks (decode 9 666411000) :=
  leaf 666411000 20202060305010102 (by decide +kernel)
theorem t136 : Blocks (decode 9 766411000) :=
  leaf 766411000 20206070106010102 (by decide +kernel)
theorem t137 : Blocks (decode 9 776411000) :=
  leaf 776411000 20206070106010102 (by decide +kernel)
theorem t138 : Blocks (decode 9 876411000) :=
  leaf 876411000 20507080206010102 (by decide +kernel)
theorem t139 : Blocks (decode 9 442221000) :=
  leaf 442221000 20202020306010202 (by decide +kernel)
theorem t140 : Blocks (decode 9 842221000) :=
  leaf 842221000 20202020306010202 (by decide +kernel)
theorem t141 : Blocks (decode 9 433221000) :=
  leaf 433221000 10101010101010101 (by decide +kernel)
theorem t142 : Blocks (decode 9 443221000) :=
  leaf 443221000 20202020306010202 (by decide +kernel)
theorem t143 : Blocks (decode 9 843221000) :=
  leaf 843221000 20202020306010202 (by decide +kernel)
theorem t144 : Blocks (decode 9 444221000) :=
  leaf 444221000 20202020306010202 (by decide +kernel)
theorem t145 : Blocks (decode 9 544221000) :=
  leaf 544221000 20202020306010202 (by decide +kernel)
theorem t146 : Blocks (decode 9 744221000) :=
  leaf 744221000 20206020205010202 (by decide +kernel)
theorem t147 : Blocks (decode 9 754221000) :=
  leaf 754221000 20206020205010202 (by decide +kernel)
theorem t148 : Blocks (decode 9 774221000) :=
  leaf 774221000 20206020205010202 (by decide +kernel)
theorem t149 : Blocks (decode 9 874221000) :=
  leaf 874221000 20506020205010202 (by decide +kernel)
theorem t150 : Blocks (decode 9 543321000) :=
  leaf 543321000 10101020202010101 (by decide +kernel)
theorem t151 : Blocks (decode 9 444321000) :=
  leaf 444321000 20202020207010102 (by decide +kernel)
theorem t152 : Blocks (decode 9 544321000) :=
  leaf 544321000 20202020306010202 (by decide +kernel)
theorem t153 : Blocks (decode 9 744321000) :=
  leaf 744321000 20206020205010202 (by decide +kernel)
theorem t154 : Blocks (decode 9 654321000) :=
  leaf 654321000 10101020202010101 (by decide +kernel)
theorem t155 : Blocks (decode 9 754321000) :=
  leaf 754321000 20206020205010202 (by decide +kernel)
theorem t156 : Blocks (decode 9 774321000) :=
  leaf 774321000 20206020205010202 (by decide +kernel)
theorem t157 : Blocks (decode 9 874321000) :=
  leaf 874321000 20506020205010202 (by decide +kernel)
theorem t158 : Blocks (decode 9 444421000) :=
  leaf 444421000 20202020207010102 (by decide +kernel)
theorem t159 : Blocks (decode 9 544421000) :=
  leaf 544421000 20202020306010202 (by decide +kernel)
theorem t160 : Blocks (decode 9 644421000) :=
  leaf 644421000 20202020207010102 (by decide +kernel)
theorem t161 : Blocks (decode 9 554421000) :=
  leaf 554421000 20202040305010202 (by decide +kernel)
theorem t162 : Blocks (decode 9 654421000) :=
  leaf 654421000 20202040305010202 (by decide +kernel)
theorem t163 : Blocks (decode 9 664421000) :=
  leaf 664421000 20202060305010102 (by decide +kernel)
theorem t164 : Blocks (decode 9 764421000) :=
  leaf 764421000 20202060305010102 (by decide +kernel)
theorem t165 : Blocks (decode 9 864421000) :=
  leaf 864421000 20202060305010102 (by decide +kernel)
theorem t166 : Blocks (decode 9 655421000) :=
  leaf 655421000 20202040404010202 (by decide +kernel)
theorem t167 : Blocks (decode 9 665421000) :=
  leaf 665421000 30303070406010202 (by decide +kernel)
theorem t168 : Blocks (decode 9 765421000) :=
  leaf 765421000 30303070406010202 (by decide +kernel)
theorem t169 : Blocks (decode 9 865421000) :=
  leaf 865421000 30303070406010202 (by decide +kernel)
theorem t170 : Blocks (decode 9 666421000) :=
  leaf 666421000 20202060305010102 (by decide +kernel)
theorem t171 : Blocks (decode 9 766421000) :=
  leaf 766421000 20206070106010102 (by decide +kernel)
theorem t172 : Blocks (decode 9 776421000) :=
  leaf 776421000 20206070106010102 (by decide +kernel)
theorem t173 : Blocks (decode 9 876421000) :=
  leaf 876421000 20507080206010102 (by decide +kernel)
theorem t174 : Blocks (decode 9 444441000) :=
  leaf 444441000 20202020207010102 (by decide +kernel)
theorem t175 : Blocks (decode 9 544441000) :=
  leaf 544441000 20202020407010102 (by decide +kernel)
theorem t176 : Blocks (decode 9 554441000) :=
  leaf 554441000 20202040607010102 (by decide +kernel)
theorem t177 : Blocks (decode 9 654441000) :=
  leaf 654441000 20202040607010102 (by decide +kernel)
theorem t178 : Blocks (decode 9 854441000) :=
  leaf 854441000 20402020607010102 (by decide +kernel)
theorem t179 : Blocks (decode 9 555441000) :=
  leaf 555441000 20202040607010102 (by decide +kernel)
theorem t180 : Blocks (decode 9 655441000) :=
  leaf 655441000 20202040607010102 (by decide +kernel)
theorem t181 : Blocks (decode 9 755441000) :=
  leaf 755441000 30303031007010102 (by decide +kernel)
theorem t182 : Blocks (decode 9 765441000) :=
  leaf 765441000 20305040607010102 (by decide +kernel)
theorem t183 : Blocks (decode 9 775441000) :=
  leaf 775441000 20305040607010102 (by decide +kernel)
theorem t184 : Blocks (decode 9 875441000) :=
  leaf 875441000 20305040607010102 (by decide +kernel)
theorem t185 : Blocks (decode 9 555541000) :=
  leaf 555541000 30303031007010102 (by decide +kernel)
theorem t186 : Blocks (decode 9 655541000) :=
  leaf 655541000 30303031007010102 (by decide +kernel)
theorem t187 : Blocks (decode 9 665541000) :=
  leaf 665541000 30303071007010102 (by decide +kernel)
theorem t188 : Blocks (decode 9 765541000) :=
  leaf 765541000 30303071007010102 (by decide +kernel)
theorem t189 : Blocks (decode 9 865541000) :=
  leaf 865541000 30303071007010102 (by decide +kernel)
theorem t190 : Blocks (decode 9 666541000) :=
  leaf 666541000 30303071007010102 (by decide +kernel)
theorem t191 : Blocks (decode 9 766541000) :=
  leaf 766541000 30303101007010102 (by decide +kernel)
theorem t192 : Blocks (decode 9 776541000) :=
  leaf 776541000 30308101007010102 (by decide +kernel)
theorem t193 : Blocks (decode 9 876541000) :=
  leaf 876541000 30308101007010102 (by decide +kernel)
theorem t194 : Blocks (decode 9 111111100) :=
  leaf 111111100 30303030304090203 (by decide +kernel)
theorem t195 : Blocks (decode 9 211111100) :=
  leaf 211111100 10303010101010102 (by decide +kernel)
theorem t196 : Blocks (decode 9 311111100) :=
  leaf 311111100 30303030304090203 (by decide +kernel)
theorem t197 : Blocks (decode 9 221111100) :=
  leaf 221111100 10303010101010102 (by decide +kernel)
theorem t198 : Blocks (decode 9 321111100) :=
  leaf 321111100 30303030304090203 (by decide +kernel)
theorem t199 : Blocks (decode 9 821111100) :=
  leaf 821111100 10303010101010102 (by decide +kernel)
theorem t200 : Blocks (decode 9 331111100) :=
  leaf 331111100 30303030304090203 (by decide +kernel)
theorem t201 : Blocks (decode 9 431111100) :=
  leaf 431111100 30303030304090203 (by decide +kernel)
theorem t202 : Blocks (decode 9 831111100) :=
  leaf 831111100 30303030304090203 (by decide +kernel)
theorem t203 : Blocks (decode 9 222111100) :=
  leaf 222111100 10101010101010101 (by decide +kernel)
theorem t204 : Blocks (decode 9 322111100) :=
  leaf 322111100 10101010101010101 (by decide +kernel)
theorem t205 : Blocks (decode 9 722111100) :=
  leaf 722111100 20204030401010202 (by decide +kernel)
theorem t206 : Blocks (decode 9 332111100) :=
  leaf 332111100 30303030304090203 (by decide +kernel)
theorem t207 : Blocks (decode 9 432111100) :=
  leaf 432111100 30303030304090203 (by decide +kernel)
theorem t208 : Blocks (decode 9 732111100) :=
  leaf 732111100 10101010101030101 (by decide +kernel)
theorem t209 : Blocks (decode 9 832111100) :=
  leaf 832111100 30303030304090203 (by decide +kernel)
theorem t210 : Blocks (decode 9 772111100) :=
  leaf 772111100 20204030401010202 (by decide +kernel)
theorem t211 : Blocks (decode 9 872111100) :=
  leaf 872111100 10102020101010101 (by decide +kernel)
theorem t212 : Blocks (decode 9 333111100) :=
  leaf 333111100 30303030304090203 (by decide +kernel)
theorem t213 : Blocks (decode 9 433111100) :=
  leaf 433111100 30303030304090203 (by decide +kernel)
theorem t214 : Blocks (decode 9 733111100) :=
  leaf 733111100 30303030304090203 (by decide +kernel)
theorem t215 : Blocks (decode 9 543111100) :=
  leaf 543111100 30303030304090203 (by decide +kernel)
theorem t216 : Blocks (decode 9 743111100) :=
  leaf 743111100 30303030304090203 (by decide +kernel)
theorem t217 : Blocks (decode 9 773111100) :=
  leaf 773111100 20204040204040102 (by decide +kernel)
theorem t218 : Blocks (decode 9 873111100) :=
  leaf 873111100 20204040204040102 (by decide +kernel)
theorem t219 : Blocks (decode 9 322211100) :=
  leaf 322211100 10101010101010101 (by decide +kernel)
theorem t220 : Blocks (decode 9 332211100) :=
  leaf 332211100 10101010101030101 (by decide +kernel)
theorem t221 : Blocks (decode 9 432211100) :=
  leaf 432211100 10101010101030101 (by decide +kernel)
theorem t222 : Blocks (decode 9 632211100) :=
  leaf 632211100 10101010101030101 (by decide +kernel)
theorem t223 : Blocks (decode 9 832211100) :=
  leaf 832211100 10101010101030101 (by decide +kernel)
theorem t224 : Blocks (decode 9 333211100) :=
  leaf 333211100 30303030304090203 (by decide +kernel)
theorem t225 : Blocks (decode 9 433211100) :=
  leaf 433211100 30303030304090203 (by decide +kernel)
theorem t226 : Blocks (decode 9 633211100) :=
  leaf 633211100 10101010101030101 (by decide +kernel)
theorem t227 : Blocks (decode 9 733211100) :=
  leaf 733211100 30303030304090203 (by decide +kernel)
theorem t228 : Blocks (decode 9 543211100) :=
  leaf 543211100 30303030304090203 (by decide +kernel)
theorem t229 : Blocks (decode 9 643211100) :=
  leaf 643211100 10101010102030101 (by decide +kernel)
theorem t230 : Blocks (decode 9 743211100) :=
  leaf 743211100 30303030304090203 (by decide +kernel)
theorem t231 : Blocks (decode 9 663211100) :=
  leaf 663211100 10201020101020101 (by decide +kernel)
theorem t232 : Blocks (decode 9 763211100) :=
  leaf 763211100 10103010101030101 (by decide +kernel)
theorem t233 : Blocks (decode 9 863211100) :=
  leaf 863211100 10201020101020101 (by decide +kernel)
theorem t234 : Blocks (decode 9 773211100) :=
  leaf 773211100 20405010101040102 (by decide +kernel)
theorem t235 : Blocks (decode 9 873211100) :=
  leaf 873211100 20405010101040102 (by decide +kernel)
theorem t236 : Blocks (decode 9 333311100) :=
  leaf 333311100 30303030304090203 (by decide +kernel)
theorem t237 : Blocks (decode 9 433311100) :=
  leaf 433311100 30303030304090203 (by decide +kernel)
theorem t238 : Blocks (decode 9 633311100) :=
  leaf 633311100 20206070101060102 (by decide +kernel)
theorem t239 : Blocks (decode 9 443311100) :=
  leaf 443311100 30303030304090203 (by decide +kernel)
theorem t240 : Blocks (decode 9 543311100) :=
  leaf 543311100 30303030304090203 (by decide +kernel)
theorem t241 : Blocks (decode 9 643311100) :=
  leaf 643311100 30303030304090203 (by decide +kernel)
theorem t242 : Blocks (decode 9 663311100) :=
  leaf 663311100 20206070101060102 (by decide +kernel)
theorem t243 : Blocks (decode 9 763311100) :=
  leaf 763311100 20204040204040102 (by decide +kernel)
theorem t244 : Blocks (decode 9 863311100) :=
  leaf 863311100 20206070101060102 (by decide +kernel)
theorem t245 : Blocks (decode 9 644311100) :=
  leaf 644311100 20204040204040102 (by decide +kernel)
theorem t246 : Blocks (decode 9 654311100) :=
  leaf 654311100 20204040204040102 (by decide +kernel)
theorem t247 : Blocks (decode 9 664311100) :=
  leaf 664311100 20204040204040102 (by decide +kernel)
theorem t248 : Blocks (decode 9 764311100) :=
  leaf 764311100 20204040204040102 (by decide +kernel)
theorem t249 : Blocks (decode 9 864311100) :=
  leaf 864311100 20204040204040102 (by decide +kernel)
theorem t250 : Blocks (decode 9 666311100) :=
  leaf 666311100 20206070101060102 (by decide +kernel)
theorem t251 : Blocks (decode 9 766311100) :=
  leaf 766311100 20206070101060102 (by decide +kernel)
theorem t252 : Blocks (decode 9 776311100) :=
  leaf 776311100 20206070101060102 (by decide +kernel)
theorem t253 : Blocks (decode 9 876311100) :=
  leaf 876311100 30307080202060102 (by decide +kernel)
theorem t254 : Blocks (decode 9 332221100) :=
  leaf 332221100 10101010101030101 (by decide +kernel)
theorem t255 : Blocks (decode 9 432221100) :=
  leaf 432221100 10101010101030101 (by decide +kernel)
theorem t256 : Blocks (decode 9 832221100) :=
  leaf 832221100 10101010101030101 (by decide +kernel)
theorem t257 : Blocks (decode 9 333221100) :=
  leaf 333221100 10101010101030101 (by decide +kernel)
theorem t258 : Blocks (decode 9 433221100) :=
  leaf 433221100 10101010101030101 (by decide +kernel)
theorem t259 : Blocks (decode 9 533221100) :=
  leaf 533221100 10101010101030101 (by decide +kernel)
theorem t260 : Blocks (decode 9 733221100) :=
  leaf 733221100 10103010101030101 (by decide +kernel)
theorem t261 : Blocks (decode 9 543221100) :=
  leaf 543221100 10102010101020101 (by decide +kernel)
theorem t262 : Blocks (decode 9 743221100) :=
  leaf 743221100 10103010101030101 (by decide +kernel)
theorem t263 : Blocks (decode 9 753221100) :=
  leaf 753221100 10102010101020101 (by decide +kernel)
theorem t264 : Blocks (decode 9 773221100) :=
  leaf 773221100 10103010101030101 (by decide +kernel)
theorem t265 : Blocks (decode 9 873221100) :=
  leaf 873221100 10203010101030101 (by decide +kernel)
theorem t266 : Blocks (decode 9 333321100) :=
  leaf 333321100 30303030304090203 (by decide +kernel)
theorem t267 : Blocks (decode 9 433321100) :=
  leaf 433321100 30303030304090203 (by decide +kernel)
theorem t268 : Blocks (decode 9 533321100) :=
  leaf 533321100 30303030304090203 (by decide +kernel)
theorem t269 : Blocks (decode 9 633321100) :=
  leaf 633321100 30303030304090203 (by decide +kernel)
theorem t270 : Blocks (decode 9 443321100) :=
  leaf 443321100 30303030304090203 (by decide +kernel)
theorem t271 : Blocks (decode 9 543321100) :=
  leaf 543321100 30303030304090203 (by decide +kernel)
theorem t272 : Blocks (decode 9 643321100) :=
  leaf 643321100 30303030304090203 (by decide +kernel)
theorem t273 : Blocks (decode 9 553321100) :=
  leaf 553321100 10201010202020101 (by decide +kernel)
theorem t274 : Blocks (decode 9 653321100) :=
  leaf 653321100 30603080402070203 (by decide +kernel)
theorem t275 : Blocks (decode 9 853321100) :=
  leaf 853321100 10201010202020101 (by decide +kernel)
theorem t276 : Blocks (decode 9 663321100) :=
  leaf 663321100 20206070101060102 (by decide +kernel)
theorem t277 : Blocks (decode 9 763321100) :=
  leaf 763321100 20204040204040102 (by decide +kernel)
theorem t278 : Blocks (decode 9 863321100) :=
  leaf 863321100 20402050101050102 (by decide +kernel)
theorem t279 : Blocks (decode 9 644321100) :=
  leaf 644321100 20204040204040102 (by decide +kernel)
theorem t280 : Blocks (decode 9 554321100) :=
  leaf 554321100 10201010202020101 (by decide +kernel)
theorem t281 : Blocks (decode 9 654321100) :=
  leaf 654321100 30603080402070203 (by decide +kernel)
theorem t282 : Blocks (decode 9 854321100) :=
  leaf 854321100 10201010202020101 (by decide +kernel)
theorem t283 : Blocks (decode 9 664321100) :=
  leaf 664321100 20204040204040102 (by decide +kernel)
theorem t284 : Blocks (decode 9 764321100) :=
  leaf 764321100 20204040204040102 (by decide +kernel)
theorem t285 : Blocks (decode 9 864321100) :=
  leaf 864321100 20402050102040102 (by decide +kernel)
theorem t286 : Blocks (decode 9 655321100) :=
  leaf 655321100 40406070603070303 (by decide +kernel)
theorem t287 : Blocks (decode 9 665321100) :=
  leaf 665321100 30603080402070203 (by decide +kernel)
theorem t288 : Blocks (decode 9 765321100) :=
  leaf 765321100 40406070603070303 (by decide +kernel)
theorem t289 : Blocks (decode 9 865321100) :=
  leaf 865321100 30603080402070203 (by decide +kernel)
theorem t290 : Blocks (decode 9 666321100) :=
  leaf 666321100 20206070101060102 (by decide +kernel)
theorem t291 : Blocks (decode 9 766321100) :=
  leaf 766321100 20206070101060102 (by decide +kernel)
theorem t292 : Blocks (decode 9 776321100) :=
  leaf 776321100 30307080202060102 (by decide +kernel)
theorem t293 : Blocks (decode 9 876321100) :=
  leaf 876321100 30307080202060102 (by decide +kernel)
theorem t294 : Blocks (decode 9 333331100) :=
  leaf 333331100 30502020601070102 (by decide +kernel)
theorem t295 : Blocks (decode 9 433331100) :=
  leaf 433331100 30303030304090203 (by decide +kernel)
theorem t296 : Blocks (decode 9 533331100) :=
  leaf 533331100 30502020601070102 (by decide +kernel)
theorem t297 : Blocks (decode 9 443331100) :=
  leaf 443331100 20204040204040102 (by decide +kernel)
theorem t298 : Blocks (decode 9 543331100) :=
  leaf 543331100 30303031002070102 (by decide +kernel)
theorem t299 : Blocks (decode 9 843331100) :=
  leaf 843331100 20202020204080102 (by decide +kernel)
theorem t300 : Blocks (decode 9 553331100) :=
  leaf 553331100 30303031002070102 (by decide +kernel)
theorem t301 : Blocks (decode 9 653331100) :=
  leaf 653331100 30303031002070102 (by decide +kernel)
theorem t302 : Blocks (decode 9 853331100) :=
  leaf 853331100 30303031002070102 (by decide +kernel)
theorem t303 : Blocks (decode 9 544331100) :=
  leaf 544331100 20204040204040102 (by decide +kernel)
theorem t304 : Blocks (decode 9 554331100) :=
  leaf 554331100 30303031002070102 (by decide +kernel)
theorem t305 : Blocks (decode 9 654331100) :=
  leaf 654331100 30303031002070102 (by decide +kernel)
theorem t306 : Blocks (decode 9 754331100) :=
  leaf 754331100 30305050606070102 (by decide +kernel)
theorem t307 : Blocks (decode 9 854331100) :=
  leaf 854331100 30303031002070102 (by decide +kernel)
theorem t308 : Blocks (decode 9 555331100) :=
  leaf 555331100 30303031002070102 (by decide +kernel)
theorem t309 : Blocks (decode 9 655331100) :=
  leaf 655331100 30303031002070102 (by decide +kernel)
theorem t310 : Blocks (decode 9 755331100) :=
  leaf 755331100 30303031002070102 (by decide +kernel)
theorem t311 : Blocks (decode 9 765331100) :=
  leaf 765331100 30303031002070102 (by decide +kernel)
theorem t312 : Blocks (decode 9 775331100) :=
  leaf 775331100 30307020802070102 (by decide +kernel)
theorem t313 : Blocks (decode 9 875331100) :=
  leaf 875331100 30307020802070102 (by decide +kernel)
theorem t314 : Blocks (decode 9 554431100) :=
  leaf 554431100 30305050606070102 (by decide +kernel)
theorem t315 : Blocks (decode 9 854431100) :=
  leaf 854431100 30305050606070102 (by decide +kernel)
theorem t316 : Blocks (decode 9 555431100) :=
  leaf 555431100 30303031002070102 (by decide +kernel)
theorem t317 : Blocks (decode 9 655431100) :=
  leaf 655431100 30305050606070102 (by decide +kernel)
theorem t318 : Blocks (decode 9 755431100) :=
  leaf 755431100 30303031002070102 (by decide +kernel)
theorem t319 : Blocks (decode 9 765431100) :=
  leaf 765431100 30305050606070102 (by decide +kernel)
theorem t320 : Blocks (decode 9 775431100) :=
  leaf 775431100 30307020802070102 (by decide +kernel)
theorem t321 : Blocks (decode 9 875431100) :=
  leaf 875431100 30307020802070102 (by decide +kernel)
theorem t322 : Blocks (decode 9 555531100) :=
  leaf 555531100 30303031002070102 (by decide +kernel)
theorem t323 : Blocks (decode 9 655531100) :=
  leaf 655531100 30303031002070102 (by decide +kernel)
theorem t324 : Blocks (decode 9 665531100) :=
  leaf 665531100 30303101002070102 (by decide +kernel)
theorem t325 : Blocks (decode 9 765531100) :=
  leaf 765531100 30303031002070102 (by decide +kernel)
theorem t326 : Blocks (decode 9 865531100) :=
  leaf 865531100 30303101002070102 (by decide +kernel)
theorem t327 : Blocks (decode 9 666531100) :=
  leaf 666531100 30303101002070102 (by decide +kernel)
theorem t328 : Blocks (decode 9 766531100) :=
  leaf 766531100 30303101002070102 (by decide +kernel)
theorem t329 : Blocks (decode 9 776531100) :=
  leaf 776531100 30308090902060102 (by decide +kernel)
theorem t330 : Blocks (decode 9 876531100) :=
  leaf 876531100 30308090902060102 (by decide +kernel)
theorem t331 : Blocks (decode 9 333222100) :=
  leaf 333222100 10101010101030101 (by decide +kernel)
theorem t332 : Blocks (decode 9 733222100) :=
  leaf 733222100 10103010101030101 (by decide +kernel)
theorem t333 : Blocks (decode 9 773222100) :=
  leaf 773222100 10103010101030101 (by decide +kernel)
theorem t334 : Blocks (decode 9 873222100) :=
  leaf 873222100 10203010101030101 (by decide +kernel)
theorem t335 : Blocks (decode 9 333322100) :=
  leaf 333322100 30303030304090203 (by decide +kernel)
theorem t336 : Blocks (decode 9 433322100) :=
  leaf 433322100 10103010101030101 (by decide +kernel)
theorem t337 : Blocks (decode 9 633322100) :=
  leaf 633322100 30303030304090203 (by decide +kernel)
theorem t338 : Blocks (decode 9 643322100) :=
  leaf 643322100 10101030102030101 (by decide +kernel)
theorem t339 : Blocks (decode 9 663322100) :=
  leaf 663322100 50505150303110304 (by decide +kernel)
theorem t340 : Blocks (decode 9 763322100) :=
  leaf 763322100 40406060202090203 (by decide +kernel)
theorem t341 : Blocks (decode 9 863322100) :=
  leaf 863322100 30603080402070203 (by decide +kernel)
theorem t342 : Blocks (decode 9 664322100) :=
  leaf 664322100 10101030102030101 (by decide +kernel)
theorem t343 : Blocks (decode 9 864322100) :=
  leaf 864322100 10201030102030101 (by decide +kernel)
theorem t344 : Blocks (decode 9 666322100) :=
  leaf 666322100 50505150303110304 (by decide +kernel)
theorem t345 : Blocks (decode 9 766322100) :=
  leaf 766322100 40410110202080203 (by decide +kernel)
theorem t346 : Blocks (decode 9 776322100) :=
  leaf 776322100 40410110202080203 (by decide +kernel)
theorem t347 : Blocks (decode 9 876322100) :=
  leaf 876322100 50913140303110304 (by decide +kernel)
theorem t348 : Blocks (decode 9 333332100) :=
  leaf 333332100 30502020601070102 (by decide +kernel)
theorem t349 : Blocks (decode 9 433332100) :=
  leaf 433332100 30303030304090203 (by decide +kernel)
theorem t350 : Blocks (decode 9 533332100) :=
  leaf 533332100 30502020601070102 (by decide +kernel)
theorem t351 : Blocks (decode 9 443332100) :=
  leaf 443332100 20202020205060202 (by decide +kernel)
theorem t352 : Blocks (decode 9 543332100) :=
  leaf 543332100 40403060604090203 (by decide +kernel)
theorem t353 : Blocks (decode 9 843332100) :=
  leaf 843332100 30403030304060202 (by decide +kernel)
theorem t354 : Blocks (decode 9 553332100) :=
  leaf 553332100 30502020601070102 (by decide +kernel)
theorem t355 : Blocks (decode 9 653332100) :=
  leaf 653332100 20202040401060102 (by decide +kernel)
theorem t356 : Blocks (decode 9 853332100) :=
  leaf 853332100 30502020601070102 (by decide +kernel)
theorem t357 : Blocks (decode 9 544332100) :=
  leaf 544332100 40404040707090303 (by decide +kernel)
theorem t358 : Blocks (decode 9 554332100) :=
  leaf 554332100 40404031104080203 (by decide +kernel)
theorem t359 : Blocks (decode 9 654332100) :=
  leaf 654332100 40403060604090203 (by decide +kernel)
theorem t360 : Blocks (decode 9 754332100) :=
  leaf 754332100 40407040707090303 (by decide +kernel)
theorem t361 : Blocks (decode 9 854332100) :=
  leaf 854332100 40703030904090203 (by decide +kernel)
theorem t362 : Blocks (decode 9 555332100) :=
  leaf 555332100 30307020802070102 (by decide +kernel)
theorem t363 : Blocks (decode 9 655332100) :=
  leaf 655332100 30307020802070102 (by decide +kernel)
theorem t364 : Blocks (decode 9 755332100) :=
  leaf 755332100 30307020802070102 (by decide +kernel)
theorem t365 : Blocks (decode 9 765332100) :=
  leaf 765332100 30307020802070102 (by decide +kernel)
theorem t366 : Blocks (decode 9 775332100) :=
  leaf 775332100 30307020802070102 (by decide +kernel)
theorem t367 : Blocks (decode 9 875332100) :=
  leaf 875332100 30507020802070102 (by decide +kernel)
theorem t368 : Blocks (decode 9 554432100) :=
  leaf 554432100 40404041007080303 (by decide +kernel)
theorem t369 : Blocks (decode 9 854432100) :=
  leaf 854432100 40804041007080303 (by decide +kernel)
theorem t370 : Blocks (decode 9 555432100) :=
  leaf 555432100 40404031104080203 (by decide +kernel)
theorem t371 : Blocks (decode 9 655432100) :=
  leaf 655432100 50606091409120404 (by decide +kernel)
theorem t372 : Blocks (decode 9 755432100) :=
  leaf 755432100 40407031104080203 (by decide +kernel)
theorem t373 : Blocks (decode 9 765432100) :=
  leaf 765432100 111020172517210708 (by decide +kernel)
theorem t374 : Blocks (decode 9 775432100) :=
  leaf 775432100 50514041506110304 (by decide +kernel)
theorem t375 : Blocks (decode 9 875432100) :=
  leaf 875432100 51014041506110304 (by decide +kernel)
theorem t376 : Blocks (decode 9 555532100) :=
  leaf 555532100 30303031002070102 (by decide +kernel)
theorem t377 : Blocks (decode 9 655532100) :=
  leaf 655532100 30303051002070102 (by decide +kernel)
theorem t378 : Blocks (decode 9 665532100) :=
  leaf 665532100 40404111402100203 (by decide +kernel)
theorem t379 : Blocks (decode 9 765532100) :=
  leaf 765532100 30305050901060102 (by decide +kernel)
theorem t380 : Blocks (decode 9 865532100) :=
  leaf 865532100 40804111402100203 (by decide +kernel)
theorem t381 : Blocks (decode 9 666532100) :=
  leaf 666532100 40404151502100203 (by decide +kernel)
theorem t382 : Blocks (decode 9 766532100) :=
  leaf 766532100 30308090902060102 (by decide +kernel)
theorem t383 : Blocks (decode 9 776532100) :=
  leaf 776532100 30308090902060102 (by decide +kernel)
theorem t384 : Blocks (decode 9 876532100) :=
  leaf 876532100 30508090902060102 (by decide +kernel)
theorem t385 : Blocks (decode 9 333333100) :=
  leaf 333333100 20202020204080102 (by decide +kernel)
theorem t386 : Blocks (decode 9 433333100) :=
  leaf 433333100 20202020204080102 (by decide +kernel)
theorem t387 : Blocks (decode 9 443333100) :=
  leaf 443333100 30303030408080102 (by decide +kernel)
theorem t388 : Blocks (decode 9 543333100) :=
  leaf 543333100 30303030408080102 (by decide +kernel)
theorem t389 : Blocks (decode 9 843333100) :=
  leaf 843333100 30303030408080102 (by decide +kernel)
theorem t390 : Blocks (decode 9 444333100) :=
  leaf 444333100 30303030408080102 (by decide +kernel)
theorem t391 : Blocks (decode 9 544333100) :=
  leaf 544333100 30303030408080102 (by decide +kernel)
theorem t392 : Blocks (decode 9 744333100) :=
  leaf 744333100 30303030408080102 (by decide +kernel)
theorem t393 : Blocks (decode 9 654333100) :=
  leaf 654333100 30303030408080102 (by decide +kernel)
theorem t394 : Blocks (decode 9 754333100) :=
  leaf 754333100 30303030408080102 (by decide +kernel)
theorem t395 : Blocks (decode 9 774333100) :=
  leaf 774333100 30307020208080102 (by decide +kernel)
theorem t396 : Blocks (decode 9 874333100) :=
  leaf 874333100 30307020208080102 (by decide +kernel)
theorem t397 : Blocks (decode 9 444433100) :=
  leaf 444433100 30303030408080102 (by decide +kernel)
theorem t398 : Blocks (decode 9 544433100) :=
  leaf 544433100 30303030408080102 (by decide +kernel)
theorem t399 : Blocks (decode 9 644433100) :=
  leaf 644433100 30303080210080102 (by decide +kernel)
theorem t400 : Blocks (decode 9 554433100) :=
  leaf 554433100 30303030408080102 (by decide +kernel)
theorem t401 : Blocks (decode 9 654433100) :=
  leaf 654433100 30303030408080102 (by decide +kernel)
theorem t402 : Blocks (decode 9 664433100) :=
  leaf 664433100 30303080210080102 (by decide +kernel)
theorem t403 : Blocks (decode 9 764433100) :=
  leaf 764433100 30303080210080102 (by decide +kernel)
theorem t404 : Blocks (decode 9 864433100) :=
  leaf 864433100 30303080210080102 (by decide +kernel)
theorem t405 : Blocks (decode 9 655433100) :=
  leaf 655433100 30303080408080102 (by decide +kernel)
theorem t406 : Blocks (decode 9 665433100) :=
  leaf 665433100 30303080408080102 (by decide +kernel)
theorem t407 : Blocks (decode 9 765433100) :=
  leaf 765433100 30305050606070102 (by decide +kernel)
theorem t408 : Blocks (decode 9 865433100) :=
  leaf 865433100 30303080408080102 (by decide +kernel)
theorem t409 : Blocks (decode 9 666433100) :=
  leaf 666433100 30303080210080102 (by decide +kernel)
theorem t410 : Blocks (decode 9 766433100) :=
  leaf 766433100 30305100210070102 (by decide +kernel)
theorem t411 : Blocks (decode 9 776433100) :=
  leaf 776433100 30308100210070102 (by decide +kernel)
theorem t412 : Blocks (decode 9 876433100) :=
  leaf 876433100 30608100210070102 (by decide +kernel)
theorem t413 : Blocks (decode 9 444443100) :=
  leaf 444443100 30303030312070102 (by decide +kernel)
theorem t414 : Blocks (decode 9 544443100) :=
  leaf 544443100 30303030512070102 (by decide +kernel)
theorem t415 : Blocks (decode 9 554443100) :=
  leaf 554443100 30303031113080102 (by decide +kernel)
theorem t416 : Blocks (decode 9 654443100) :=
  leaf 654443100 30303031113080102 (by decide +kernel)
theorem t417 : Blocks (decode 9 854443100) :=
  leaf 854443100 30303031113080102 (by decide +kernel)
theorem t418 : Blocks (decode 9 555443100) :=
  leaf 555443100 30303031113080102 (by decide +kernel)
theorem t419 : Blocks (decode 9 655443100) :=
  leaf 655443100 30303031113080102 (by decide +kernel)
theorem t420 : Blocks (decode 9 755443100) :=
  leaf 755443100 30303031113080102 (by decide +kernel)
theorem t421 : Blocks (decode 9 765443100) :=
  leaf 765443100 30310031113080102 (by decide +kernel)
theorem t422 : Blocks (decode 9 775443100) :=
  leaf 775443100 30310031113080102 (by decide +kernel)
theorem t423 : Blocks (decode 9 875443100) :=
  leaf 875443100 30310031113080102 (by decide +kernel)
theorem t424 : Blocks (decode 9 555543100) :=
  leaf 555543100 30303031113080102 (by decide +kernel)
theorem t425 : Blocks (decode 9 655543100) :=
  leaf 655543100 30306061413080102 (by decide +kernel)
theorem t426 : Blocks (decode 9 665543100) :=
  leaf 665543100 30306061413080102 (by decide +kernel)
theorem t427 : Blocks (decode 9 765543100) :=
  leaf 765543100 30306061413080102 (by decide +kernel)
theorem t428 : Blocks (decode 9 865543100) :=
  leaf 865543100 30303131413080102 (by decide +kernel)
theorem t429 : Blocks (decode 9 666543100) :=
  leaf 666543100 30303131413080102 (by decide +kernel)
theorem t430 : Blocks (decode 9 766543100) :=
  leaf 766543100 30307131413080102 (by decide +kernel)
theorem t431 : Blocks (decode 9 776543100) :=
  leaf 776543100 30307131413080102 (by decide +kernel)
theorem t432 : Blocks (decode 9 876543100) :=
  leaf 876543100 30710131413080102 (by decide +kernel)
theorem t433 : Blocks (decode 9 111111110) :=
  leaf 111111110 30303030304090203 (by decide +kernel)
theorem t434 : Blocks (decode 9 211111110) :=
  leaf 211111110 20202020305020301 (by decide +kernel)
theorem t435 : Blocks (decode 9 221111110) :=
  leaf 221111110 20202020305020301 (by decide +kernel)
theorem t436 : Blocks (decode 9 321111110) :=
  leaf 321111110 20202020305020301 (by decide +kernel)
theorem t437 : Blocks (decode 9 821111110) :=
  leaf 821111110 20202020306010202 (by decide +kernel)
theorem t438 : Blocks (decode 9 222111110) :=
  leaf 222111110 20202020305020301 (by decide +kernel)
theorem t439 : Blocks (decode 9 322111110) :=
  leaf 322111110 20202020305020301 (by decide +kernel)
theorem t440 : Blocks (decode 9 722111110) :=
  leaf 722111110 10304010104010301 (by decide +kernel)
theorem t441 : Blocks (decode 9 432111110) :=
  leaf 432111110 20202020305020301 (by decide +kernel)
theorem t442 : Blocks (decode 9 732111110) :=
  leaf 732111110 10101010101030101 (by decide +kernel)
theorem t443 : Blocks (decode 9 772111110) :=
  leaf 772111110 10304010104010301 (by decide +kernel)
theorem t444 : Blocks (decode 9 872111110) :=
  leaf 872111110 10304010104010301 (by decide +kernel)
theorem t445 : Blocks (decode 9 222211110) :=
  leaf 222211110 20202020305020301 (by decide +kernel)
theorem t446 : Blocks (decode 9 322211110) :=
  leaf 322211110 20202020305020301 (by decide +kernel)
theorem t447 : Blocks (decode 9 622211110) :=
  leaf 622211110 10103050501010301 (by decide +kernel)
theorem t448 : Blocks (decode 9 332211110) :=
  leaf 332211110 20202020305020301 (by decide +kernel)
theorem t449 : Blocks (decode 9 432211110) :=
  leaf 432211110 20202020305020301 (by decide +kernel)
theorem t450 : Blocks (decode 9 632211110) :=
  leaf 632211110 20202020305020301 (by decide +kernel)
theorem t451 : Blocks (decode 9 662211110) :=
  leaf 662211110 10103050501010301 (by decide +kernel)
theorem t452 : Blocks (decode 9 762211110) :=
  leaf 762211110 10103050501010301 (by decide +kernel)
theorem t453 : Blocks (decode 9 862211110) :=
  leaf 862211110 20205060101050401 (by decide +kernel)
theorem t454 : Blocks (decode 9 633211110) :=
  leaf 633211110 20202020305020301 (by decide +kernel)
theorem t455 : Blocks (decode 9 543211110) :=
  leaf 543211110 20202020305020301 (by decide +kernel)
theorem t456 : Blocks (decode 9 643211110) :=
  leaf 643211110 20202020305020301 (by decide +kernel)
theorem t457 : Blocks (decode 9 663211110) :=
  leaf 663211110 10103050501010301 (by decide +kernel)
theorem t458 : Blocks (decode 9 763211110) :=
  leaf 763211110 20205060101050401 (by decide +kernel)
theorem t459 : Blocks (decode 9 863211110) :=
  leaf 863211110 20205060101050401 (by decide +kernel)
theorem t460 : Blocks (decode 9 666211110) :=
  leaf 666211110 10103050501010301 (by decide +kernel)
theorem t461 : Blocks (decode 9 766211110) :=
  leaf 766211110 10103050501010301 (by decide +kernel)
theorem t462 : Blocks (decode 9 776211110) :=
  leaf 776211110 20205060101050401 (by decide +kernel)
theorem t463 : Blocks (decode 9 876211110) :=
  leaf 876211110 10304050105010301 (by decide +kernel)
theorem t464 : Blocks (decode 9 222221110) :=
  leaf 222221110 20202020305020301 (by decide +kernel)
theorem t465 : Blocks (decode 9 322221110) :=
  leaf 322221110 20202020305020301 (by decide +kernel)
theorem t466 : Blocks (decode 9 522221110) :=
  leaf 522221110 20202020305020301 (by decide +kernel)
theorem t467 : Blocks (decode 9 332221110) :=
  leaf 332221110 20202020305020301 (by decide +kernel)
theorem t468 : Blocks (decode 9 432221110) :=
  leaf 432221110 20202020305020301 (by decide +kernel)
theorem t469 : Blocks (decode 9 532221110) :=
  leaf 532221110 20202020305020301 (by decide +kernel)
theorem t470 : Blocks (decode 9 832221110) :=
  leaf 832221110 20202020305020301 (by decide +kernel)
theorem t471 : Blocks (decode 9 552221110) :=
  leaf 552221110 20202020305020301 (by decide +kernel)
theorem t472 : Blocks (decode 9 652221110) :=
  leaf 652221110 20202020305020301 (by decide +kernel)
theorem t473 : Blocks (decode 9 852221110) :=
  leaf 852221110 20202020706010301 (by decide +kernel)
theorem t474 : Blocks (decode 9 433221110) :=
  leaf 433221110 20202020305020301 (by decide +kernel)
theorem t475 : Blocks (decode 9 533221110) :=
  leaf 533221110 20202020305020301 (by decide +kernel)
theorem t476 : Blocks (decode 9 543221110) :=
  leaf 543221110 20202020305020301 (by decide +kernel)
theorem t477 : Blocks (decode 9 553221110) :=
  leaf 553221110 20202020305020301 (by decide +kernel)
theorem t478 : Blocks (decode 9 653221110) :=
  leaf 653221110 20202020305020301 (by decide +kernel)
theorem t479 : Blocks (decode 9 753221110) :=
  leaf 753221110 20202020305020301 (by decide +kernel)
theorem t480 : Blocks (decode 9 853221110) :=
  leaf 853221110 10103050501010301 (by decide +kernel)
theorem t481 : Blocks (decode 9 555221110) :=
  leaf 555221110 10103050501010301 (by decide +kernel)
theorem t482 : Blocks (decode 9 655221110) :=
  leaf 655221110 10103050501010301 (by decide +kernel)
theorem t483 : Blocks (decode 9 755221110) :=
  leaf 755221110 10103050501010301 (by decide +kernel)
theorem t484 : Blocks (decode 9 765221110) :=
  leaf 765221110 10103050501010301 (by decide +kernel)
theorem t485 : Blocks (decode 9 775221110) :=
  leaf 775221110 10103050501010301 (by decide +kernel)
theorem t486 : Blocks (decode 9 875221110) :=
  leaf 875221110 10103050501010301 (by decide +kernel)
theorem t487 : Blocks (decode 9 543321110) :=
  leaf 543321110 20202020305020301 (by decide +kernel)
theorem t488 : Blocks (decode 9 553321110) :=
  leaf 553321110 20202020305020301 (by decide +kernel)
theorem t489 : Blocks (decode 9 853321110) :=
  leaf 853321110 20202050405020301 (by decide +kernel)
theorem t490 : Blocks (decode 9 554321110) :=
  leaf 554321110 20202020305020301 (by decide +kernel)
theorem t491 : Blocks (decode 9 654321110) :=
  leaf 654321110 20202020305020301 (by decide +kernel)
theorem t492 : Blocks (decode 9 854321110) :=
  leaf 854321110 20202020305020301 (by decide +kernel)
theorem t493 : Blocks (decode 9 555321110) :=
  leaf 555321110 20202050405020301 (by decide +kernel)
theorem t494 : Blocks (decode 9 655321110) :=
  leaf 655321110 20202050405020301 (by decide +kernel)
theorem t495 : Blocks (decode 9 755321110) :=
  leaf 755321110 20205020602050401 (by decide +kernel)
theorem t496 : Blocks (decode 9 765321110) :=
  leaf 765321110 20202050405020301 (by decide +kernel)
theorem t497 : Blocks (decode 9 775321110) :=
  leaf 775321110 20205020602050401 (by decide +kernel)
theorem t498 : Blocks (decode 9 875321110) :=
  leaf 875321110 10203010301010201 (by decide +kernel)
theorem t499 : Blocks (decode 9 555521110) :=
  leaf 555521110 20202020706010301 (by decide +kernel)
theorem t500 : Blocks (decode 9 655521110) :=
  leaf 655521110 10103050501010301 (by decide +kernel)
theorem t501 : Blocks (decode 9 665521110) :=
  leaf 665521110 10103050501010301 (by decide +kernel)
theorem t502 : Blocks (decode 9 765521110) :=
  leaf 765521110 10103050501010301 (by decide +kernel)
theorem t503 : Blocks (decode 9 865521110) :=
  leaf 865521110 10103050501010301 (by decide +kernel)
theorem t504 : Blocks (decode 9 666521110) :=
  leaf 666521110 10103050501010301 (by decide +kernel)
theorem t505 : Blocks (decode 9 766521110) :=
  leaf 766521110 10103050501010301 (by decide +kernel)
theorem t506 : Blocks (decode 9 776521110) :=
  leaf 776521110 10103050501010301 (by decide +kernel)
theorem t507 : Blocks (decode 9 876521110) :=
  leaf 876521110 10304050501010301 (by decide +kernel)
theorem t508 : Blocks (decode 9 222222110) :=
  leaf 222222110 20202020204050401 (by decide +kernel)
theorem t509 : Blocks (decode 9 322222110) :=
  leaf 322222110 20202020204050401 (by decide +kernel)
theorem t510 : Blocks (decode 9 422222110) :=
  leaf 422222110 20202020204050401 (by decide +kernel)
theorem t511 : Blocks (decode 9 332222110) :=
  leaf 332222110 20202020204050401 (by decide +kernel)
theorem t512 : Blocks (decode 9 432222110) :=
  leaf 432222110 20202020204050401 (by decide +kernel)
theorem t513 : Blocks (decode 9 832222110) :=
  leaf 832222110 20202020204050401 (by decide +kernel)
theorem t514 : Blocks (decode 9 442222110) :=
  leaf 442222110 20202020204050401 (by decide +kernel)
theorem t515 : Blocks (decode 9 542222110) :=
  leaf 542222110 20202020204050401 (by decide +kernel)
theorem t516 : Blocks (decode 9 842222110) :=
  leaf 842222110 20202020204050401 (by decide +kernel)
theorem t517 : Blocks (decode 9 333222110) :=
  leaf 333222110 20202020305020301 (by decide +kernel)
theorem t518 : Blocks (decode 9 433222110) :=
  leaf 433222110 20202020305020301 (by decide +kernel)
theorem t519 : Blocks (decode 9 443222110) :=
  leaf 443222110 20202020305020301 (by decide +kernel)
theorem t520 : Blocks (decode 9 543222110) :=
  leaf 543222110 20202020305020301 (by decide +kernel)
theorem t521 : Blocks (decode 9 743222110) :=
  leaf 743222110 20202020305020301 (by decide +kernel)
theorem t522 : Blocks (decode 9 843222110) :=
  leaf 843222110 20202020305020301 (by decide +kernel)
theorem t523 : Blocks (decode 9 444222110) :=
  leaf 444222110 20202020504050401 (by decide +kernel)
theorem t524 : Blocks (decode 9 544222110) :=
  leaf 544222110 20202020504050401 (by decide +kernel)
theorem t525 : Blocks (decode 9 744222110) :=
  leaf 744222110 10103010104010301 (by decide +kernel)
theorem t526 : Blocks (decode 9 654222110) :=
  leaf 654222110 20202020504050401 (by decide +kernel)
theorem t527 : Blocks (decode 9 754222110) :=
  leaf 754222110 20202020305020301 (by decide +kernel)
theorem t528 : Blocks (decode 9 774222110) :=
  leaf 774222110 10304010104010301 (by decide +kernel)
theorem t529 : Blocks (decode 9 874222110) :=
  leaf 874222110 10304010104010301 (by decide +kernel)
theorem t530 : Blocks (decode 9 433322110) :=
  leaf 433322110 20202020305020301 (by decide +kernel)
theorem t531 : Blocks (decode 9 443322110) :=
  leaf 443322110 20202020305020301 (by decide +kernel)
theorem t532 : Blocks (decode 9 543322110) :=
  leaf 543322110 20202020305020301 (by decide +kernel)
theorem t533 : Blocks (decode 9 643322110) :=
  leaf 643322110 20202020305020301 (by decide +kernel)
theorem t534 : Blocks (decode 9 843322110) :=
  leaf 843322110 20202020305020301 (by decide +kernel)
theorem t535 : Blocks (decode 9 444322110) :=
  leaf 444322110 20202020305020301 (by decide +kernel)
theorem t536 : Blocks (decode 9 544322110) :=
  leaf 544322110 20202020305020301 (by decide +kernel)
theorem t537 : Blocks (decode 9 644322110) :=
  leaf 644322110 20202020305020301 (by decide +kernel)
theorem t538 : Blocks (decode 9 744322110) :=
  leaf 744322110 20202020305020301 (by decide +kernel)
theorem t539 : Blocks (decode 9 654322110) :=
  leaf 654322110 20202020305020301 (by decide +kernel)
theorem t540 : Blocks (decode 9 754322110) :=
  leaf 754322110 20202020305020301 (by decide +kernel)
theorem t541 : Blocks (decode 9 764322110) :=
  leaf 764322110 20202020305020301 (by decide +kernel)
theorem t542 : Blocks (decode 9 774322110) :=
  leaf 774322110 10304010104010301 (by decide +kernel)
theorem t543 : Blocks (decode 9 874322110) :=
  leaf 874322110 20202020305020301 (by decide +kernel)
theorem t544 : Blocks (decode 9 444422110) :=
  leaf 444422110 20101010306010301 (by decide +kernel)
theorem t545 : Blocks (decode 9 544422110) :=
  leaf 544422110 20202020305020301 (by decide +kernel)
theorem t546 : Blocks (decode 9 644422110) :=
  leaf 644422110 20201030306010301 (by decide +kernel)
theorem t547 : Blocks (decode 9 554422110) :=
  leaf 554422110 20202020305020301 (by decide +kernel)
theorem t548 : Blocks (decode 9 654422110) :=
  leaf 654422110 20202020305020301 (by decide +kernel)
theorem t549 : Blocks (decode 9 664422110) :=
  leaf 664422110 20201030306010301 (by decide +kernel)
theorem t550 : Blocks (decode 9 764422110) :=
  leaf 764422110 20202020305020301 (by decide +kernel)
theorem t551 : Blocks (decode 9 864422110) :=
  leaf 864422110 20201030306010301 (by decide +kernel)
theorem t552 : Blocks (decode 9 655422110) :=
  leaf 655422110 20202020305020301 (by decide +kernel)
theorem t553 : Blocks (decode 9 665422110) :=
  leaf 665422110 20201030306010301 (by decide +kernel)
theorem t554 : Blocks (decode 9 765422110) :=
  leaf 765422110 20202020305020301 (by decide +kernel)
theorem t555 : Blocks (decode 9 865422110) :=
  leaf 865422110 20201030306010301 (by decide +kernel)
theorem t556 : Blocks (decode 9 666422110) :=
  leaf 666422110 10103050105010301 (by decide +kernel)
theorem t557 : Blocks (decode 9 766422110) :=
  leaf 766422110 10103050105010301 (by decide +kernel)
theorem t558 : Blocks (decode 9 776422110) :=
  leaf 776422110 10304050105010301 (by decide +kernel)
theorem t559 : Blocks (decode 9 876422110) :=
  leaf 876422110 10304050105010301 (by decide +kernel)
theorem t560 : Blocks (decode 9 443332110) :=
  leaf 443332110 20202020305020301 (by decide +kernel)
theorem t561 : Blocks (decode 9 843332110) :=
  leaf 843332110 20202020305020301 (by decide +kernel)
theorem t562 : Blocks (decode 9 444332110) :=
  leaf 444332110 20202020305020301 (by decide +kernel)
theorem t563 : Blocks (decode 9 544332110) :=
  leaf 544332110 20202020305020301 (by decide +kernel)
theorem t564 : Blocks (decode 9 744332110) :=
  leaf 744332110 20202020305020301 (by decide +kernel)
theorem t565 : Blocks (decode 9 754332110) :=
  leaf 754332110 20202020305020301 (by decide +kernel)
theorem t566 : Blocks (decode 9 774332110) :=
  leaf 774332110 20205020205020301 (by decide +kernel)
theorem t567 : Blocks (decode 9 874332110) :=
  leaf 874332110 20202020305020301 (by decide +kernel)
theorem t568 : Blocks (decode 9 444432110) :=
  leaf 444432110 20202020305020301 (by decide +kernel)
theorem t569 : Blocks (decode 9 544432110) :=
  leaf 544432110 20202020305020301 (by decide +kernel)
theorem t570 : Blocks (decode 9 644432110) :=
  leaf 644432110 20202020305020301 (by decide +kernel)
theorem t571 : Blocks (decode 9 554432110) :=
  leaf 554432110 20202020305020301 (by decide +kernel)
theorem t572 : Blocks (decode 9 654432110) :=
  leaf 654432110 20202020305020301 (by decide +kernel)
theorem t573 : Blocks (decode 9 664432110) :=
  leaf 664432110 20201030306010301 (by decide +kernel)
theorem t574 : Blocks (decode 9 764432110) :=
  leaf 764432110 20202020305020301 (by decide +kernel)
theorem t575 : Blocks (decode 9 864432110) :=
  leaf 864432110 20201030306010301 (by decide +kernel)
theorem t576 : Blocks (decode 9 655432110) :=
  leaf 655432110 20202020305020301 (by decide +kernel)
theorem t577 : Blocks (decode 9 665432110) :=
  leaf 665432110 20202050405020301 (by decide +kernel)
theorem t578 : Blocks (decode 9 765432110) :=
  leaf 765432110 20202020305020301 (by decide +kernel)
theorem t579 : Blocks (decode 9 865432110) :=
  leaf 865432110 20202050405020301 (by decide +kernel)
theorem t580 : Blocks (decode 9 666432110) :=
  leaf 666432110 20202050405020301 (by decide +kernel)
theorem t581 : Blocks (decode 9 766432110) :=
  leaf 766432110 20202050405020301 (by decide +kernel)
theorem t582 : Blocks (decode 9 776432110) :=
  leaf 776432110 10304050105010301 (by decide +kernel)
theorem t583 : Blocks (decode 9 876432110) :=
  leaf 876432110 10304050105010301 (by decide +kernel)
theorem t584 : Blocks (decode 9 444442110) :=
  leaf 444442110 20101010306010301 (by decide +kernel)
theorem t585 : Blocks (decode 9 544442110) :=
  leaf 544442110 20201030306010301 (by decide +kernel)
theorem t586 : Blocks (decode 9 554442110) :=
  leaf 554442110 20101010306010301 (by decide +kernel)
theorem t587 : Blocks (decode 9 654442110) :=
  leaf 654442110 20201030306010301 (by decide +kernel)
theorem t588 : Blocks (decode 9 854442110) :=
  leaf 854442110 20201030306010301 (by decide +kernel)
theorem t589 : Blocks (decode 9 555442110) :=
  leaf 555442110 20202020606010301 (by decide +kernel)
theorem t590 : Blocks (decode 9 655442110) :=
  leaf 655442110 20201030306010301 (by decide +kernel)
theorem t591 : Blocks (decode 9 755442110) :=
  leaf 755442110 20202020706010301 (by decide +kernel)
theorem t592 : Blocks (decode 9 765442110) :=
  leaf 765442110 20203030406010301 (by decide +kernel)
theorem t593 : Blocks (decode 9 775442110) :=
  leaf 775442110 20205020606010301 (by decide +kernel)
theorem t594 : Blocks (decode 9 875442110) :=
  leaf 875442110 20205020606010301 (by decide +kernel)
theorem t595 : Blocks (decode 9 555542110) :=
  leaf 555542110 20202020706010301 (by decide +kernel)
theorem t596 : Blocks (decode 9 655542110) :=
  leaf 655542110 20202020706010301 (by decide +kernel)
theorem t597 : Blocks (decode 9 665542110) :=
  leaf 665542110 20202060706010301 (by decide +kernel)
theorem t598 : Blocks (decode 9 765542110) :=
  leaf 765542110 20202020706010301 (by decide +kernel)
theorem t599 : Blocks (decode 9 865542110) :=
  leaf 865542110 20202060706010301 (by decide +kernel)
theorem t600 : Blocks (decode 9 666542110) :=
  leaf 666542110 20202060706010301 (by decide +kernel)
theorem t601 : Blocks (decode 9 766542110) :=
  leaf 766542110 20202060706010301 (by decide +kernel)
theorem t602 : Blocks (decode 9 776542110) :=
  leaf 776542110 20205060706010301 (by decide +kernel)
theorem t603 : Blocks (decode 9 876542110) :=
  leaf 876542110 20205060706010301 (by decide +kernel)
theorem t604 : Blocks (decode 9 222222210) :=
  leaf 222222210 20201010103030401 (by decide +kernel)
theorem t605 : Blocks (decode 9 322222210) :=
  leaf 322222210 20201010103030401 (by decide +kernel)
theorem t606 : Blocks (decode 9 332222210) :=
  leaf 332222210 20201010103030401 (by decide +kernel)
theorem t607 : Blocks (decode 9 432222210) :=
  leaf 432222210 20201010103030401 (by decide +kernel)
theorem t608 : Blocks (decode 9 832222210) :=
  leaf 832222210 20202020204050401 (by decide +kernel)
theorem t609 : Blocks (decode 9 333222210) :=
  leaf 333222210 20202020204050401 (by decide +kernel)
theorem t610 : Blocks (decode 9 433222210) :=
  leaf 433222210 20202020204050401 (by decide +kernel)
theorem t611 : Blocks (decode 9 733222210) :=
  leaf 733222210 20202020204050401 (by decide +kernel)
theorem t612 : Blocks (decode 9 543222210) :=
  leaf 543222210 20202020204050401 (by decide +kernel)
theorem t613 : Blocks (decode 9 743222210) :=
  leaf 743222210 20202020204050401 (by decide +kernel)
theorem t614 : Blocks (decode 9 773222210) :=
  leaf 773222210 20205060101050401 (by decide +kernel)
theorem t615 : Blocks (decode 9 873222210) :=
  leaf 873222210 20202020204050401 (by decide +kernel)
theorem t616 : Blocks (decode 9 333322210) :=
  leaf 333322210 20202020204050401 (by decide +kernel)
theorem t617 : Blocks (decode 9 433322210) :=
  leaf 433322210 20202020204050401 (by decide +kernel)
theorem t618 : Blocks (decode 9 633322210) :=
  leaf 633322210 20202020204050401 (by decide +kernel)
theorem t619 : Blocks (decode 9 443322210) :=
  leaf 443322210 20202020204050401 (by decide +kernel)
theorem t620 : Blocks (decode 9 543322210) :=
  leaf 543322210 20202020204050401 (by decide +kernel)
theorem t621 : Blocks (decode 9 643322210) :=
  leaf 643322210 20202020204050401 (by decide +kernel)
theorem t622 : Blocks (decode 9 663322210) :=
  leaf 663322210 20202050103050401 (by decide +kernel)
theorem t623 : Blocks (decode 9 763322210) :=
  leaf 763322210 20202020204050401 (by decide +kernel)
theorem t624 : Blocks (decode 9 863322210) :=
  leaf 863322210 20202050103050401 (by decide +kernel)
theorem t625 : Blocks (decode 9 644322210) :=
  leaf 644322210 20202020204050401 (by decide +kernel)
theorem t626 : Blocks (decode 9 654322210) :=
  leaf 654322210 20202020204050401 (by decide +kernel)
theorem t627 : Blocks (decode 9 664322210) :=
  leaf 664322210 20202050103050401 (by decide +kernel)
theorem t628 : Blocks (decode 9 764322210) :=
  leaf 764322210 20202020204050401 (by decide +kernel)
theorem t629 : Blocks (decode 9 864322210) :=
  leaf 864322210 20202050103050401 (by decide +kernel)
theorem t630 : Blocks (decode 9 666322210) :=
  leaf 666322210 20202050103050401 (by decide +kernel)
theorem t631 : Blocks (decode 9 766322210) :=
  leaf 766322210 20205060101050401 (by decide +kernel)
theorem t632 : Blocks (decode 9 776322210) :=
  leaf 776322210 20205060101050401 (by decide +kernel)
theorem t633 : Blocks (decode 9 876322210) :=
  leaf 876322210 20205060101050401 (by decide +kernel)
theorem t634 : Blocks (decode 9 333332210) :=
  leaf 333332210 20202020202080401 (by decide +kernel)
theorem t635 : Blocks (decode 9 433332210) :=
  leaf 433332210 20202020204050401 (by decide +kernel)
theorem t636 : Blocks (decode 9 533332210) :=
  leaf 533332210 20202020205080401 (by decide +kernel)
theorem t637 : Blocks (decode 9 443332210) :=
  leaf 443332210 20202020204050401 (by decide +kernel)
theorem t638 : Blocks (decode 9 543332210) :=
  leaf 543332210 20202020204050401 (by decide +kernel)
theorem t639 : Blocks (decode 9 843332210) :=
  leaf 843332210 20202020204050401 (by decide +kernel)
theorem t640 : Blocks (decode 9 553332210) :=
  leaf 553332210 20202020801070401 (by decide +kernel)
theorem t641 : Blocks (decode 9 653332210) :=
  leaf 653332210 20202020205080401 (by decide +kernel)
theorem t642 : Blocks (decode 9 853332210) :=
  leaf 853332210 20202020801070401 (by decide +kernel)
theorem t643 : Blocks (decode 9 544332210) :=
  leaf 544332210 20202020204050401 (by decide +kernel)
theorem t644 : Blocks (decode 9 554332210) :=
  leaf 554332210 20202020504050401 (by decide +kernel)
theorem t645 : Blocks (decode 9 654332210) :=
  leaf 654332210 20202020204050401 (by decide +kernel)
theorem t646 : Blocks (decode 9 754332210) :=
  leaf 754332210 20202020204050401 (by decide +kernel)
theorem t647 : Blocks (decode 9 854332210) :=
  leaf 854332210 20202020504050401 (by decide +kernel)
theorem t648 : Blocks (decode 9 555332210) :=
  leaf 555332210 20202020801070401 (by decide +kernel)
theorem t649 : Blocks (decode 9 655332210) :=
  leaf 655332210 20202020801070401 (by decide +kernel)
theorem t650 : Blocks (decode 9 755332210) :=
  leaf 755332210 20202020801070401 (by decide +kernel)
theorem t651 : Blocks (decode 9 765332210) :=
  leaf 765332210 20202020801070401 (by decide +kernel)
theorem t652 : Blocks (decode 9 775332210) :=
  leaf 775332210 20206020701070401 (by decide +kernel)
theorem t653 : Blocks (decode 9 875332210) :=
  leaf 875332210 20206020701070401 (by decide +kernel)
theorem t654 : Blocks (decode 9 554432210) :=
  leaf 554432210 20202020504050401 (by decide +kernel)
theorem t655 : Blocks (decode 9 854432210) :=
  leaf 854432210 20202020504050401 (by decide +kernel)
theorem t656 : Blocks (decode 9 555432210) :=
  leaf 555432210 20202020504050401 (by decide +kernel)
theorem t657 : Blocks (decode 9 655432210) :=
  leaf 655432210 20202020504050401 (by decide +kernel)
theorem t658 : Blocks (decode 9 755432210) :=
  leaf 755432210 20202020504050401 (by decide +kernel)
theorem t659 : Blocks (decode 9 765432210) :=
  leaf 765432210 20202020504050401 (by decide +kernel)
theorem t660 : Blocks (decode 9 775432210) :=
  leaf 775432210 20205020602050401 (by decide +kernel)
theorem t661 : Blocks (decode 9 875432210) :=
  leaf 875432210 20205020602050401 (by decide +kernel)
theorem t662 : Blocks (decode 9 555532210) :=
  leaf 555532210 20202020801070401 (by decide +kernel)
theorem t663 : Blocks (decode 9 655532210) :=
  leaf 655532210 20202020801070401 (by decide +kernel)
theorem t664 : Blocks (decode 9 665532210) :=
  leaf 665532210 20202070801070401 (by decide +kernel)
theorem t665 : Blocks (decode 9 765532210) :=
  leaf 765532210 20202070801070401 (by decide +kernel)
theorem t666 : Blocks (decode 9 865532210) :=
  leaf 865532210 20202070801070401 (by decide +kernel)
theorem t667 : Blocks (decode 9 666532210) :=
  leaf 666532210 20202070801070401 (by decide +kernel)
theorem t668 : Blocks (decode 9 766532210) :=
  leaf 766532210 20202070801070401 (by decide +kernel)
theorem t669 : Blocks (decode 9 776532210) :=
  leaf 776532210 20206070801070401 (by decide +kernel)
theorem t670 : Blocks (decode 9 876532210) :=
  leaf 876532210 20206070801070401 (by decide +kernel)
theorem t671 : Blocks (decode 9 333333210) :=
  leaf 333333210 20202020202080401 (by decide +kernel)
theorem t672 : Blocks (decode 9 433333210) :=
  leaf 433333210 20202020205080401 (by decide +kernel)
theorem t673 : Blocks (decode 9 443333210) :=
  leaf 443333210 20202020205080401 (by decide +kernel)
theorem t674 : Blocks (decode 9 543333210) :=
  leaf 543333210 20202020205080401 (by decide +kernel)
theorem t675 : Blocks (decode 9 843333210) :=
  leaf 843333210 20202020205080401 (by decide +kernel)
theorem t676 : Blocks (decode 9 444333210) :=
  leaf 444333210 20202020205080401 (by decide +kernel)
theorem t677 : Blocks (decode 9 544333210) :=
  leaf 544333210 20202020205080401 (by decide +kernel)
theorem t678 : Blocks (decode 9 744333210) :=
  leaf 744333210 20202020205080401 (by decide +kernel)
theorem t679 : Blocks (decode 9 654333210) :=
  leaf 654333210 20202020205080401 (by decide +kernel)
theorem t680 : Blocks (decode 9 754333210) :=
  leaf 754333210 20202020205080401 (by decide +kernel)
theorem t681 : Blocks (decode 9 774333210) :=
  leaf 774333210 20206020207080401 (by decide +kernel)
theorem t682 : Blocks (decode 9 874333210) :=
  leaf 874333210 20206020207080401 (by decide +kernel)
theorem t683 : Blocks (decode 9 444433210) :=
  leaf 444433210 20202020209070401 (by decide +kernel)
theorem t684 : Blocks (decode 9 544433210) :=
  leaf 544433210 20202020205080401 (by decide +kernel)
theorem t685 : Blocks (decode 9 644433210) :=
  leaf 644433210 20202020209070401 (by decide +kernel)
theorem t686 : Blocks (decode 9 554433210) :=
  leaf 554433210 20202020505080401 (by decide +kernel)
theorem t687 : Blocks (decode 9 654433210) :=
  leaf 654433210 20202080208080401 (by decide +kernel)
theorem t688 : Blocks (decode 9 664433210) :=
  leaf 664433210 20202080208080401 (by decide +kernel)
theorem t689 : Blocks (decode 9 764433210) :=
  leaf 764433210 20206020207080401 (by decide +kernel)
theorem t690 : Blocks (decode 9 864433210) :=
  leaf 864433210 20202080208080401 (by decide +kernel)
theorem t691 : Blocks (decode 9 655433210) :=
  leaf 655433210 20202020505080401 (by decide +kernel)
theorem t692 : Blocks (decode 9 665433210) :=
  leaf 665433210 20202080208080401 (by decide +kernel)
theorem t693 : Blocks (decode 9 765433210) :=
  leaf 765433210 20204040505080401 (by decide +kernel)
theorem t694 : Blocks (decode 9 865433210) :=
  leaf 865433210 20202080208080401 (by decide +kernel)
theorem t695 : Blocks (decode 9 666433210) :=
  leaf 666433210 20202080208080401 (by decide +kernel)
theorem t696 : Blocks (decode 9 766433210) :=
  leaf 766433210 20202080208080401 (by decide +kernel)
theorem t697 : Blocks (decode 9 776433210) :=
  leaf 776433210 20206070208080401 (by decide +kernel)
theorem t698 : Blocks (decode 9 876433210) :=
  leaf 876433210 20206070208080401 (by decide +kernel)
theorem t699 : Blocks (decode 9 444443210) :=
  leaf 444443210 20202020209070401 (by decide +kernel)
theorem t700 : Blocks (decode 9 544443210) :=
  leaf 544443210 20202020409070401 (by decide +kernel)
theorem t701 : Blocks (decode 9 554443210) :=
  leaf 554443210 20202020409070401 (by decide +kernel)
theorem t702 : Blocks (decode 9 654443210) :=
  leaf 654443210 20202040409070401 (by decide +kernel)
theorem t703 : Blocks (decode 9 854443210) :=
  leaf 854443210 20402020509070401 (by decide +kernel)
theorem t704 : Blocks (decode 9 555443210) :=
  leaf 555443210 20202020909070401 (by decide +kernel)
theorem t705 : Blocks (decode 9 655443210) :=
  leaf 655443210 20202040409070401 (by decide +kernel)
theorem t706 : Blocks (decode 9 755443210) :=
  leaf 755443210 20204020709070401 (by decide +kernel)
theorem t707 : Blocks (decode 9 765443210) :=
  leaf 765443210 20204040509070401 (by decide +kernel)
theorem t708 : Blocks (decode 9 775443210) :=
  leaf 775443210 20204020709070401 (by decide +kernel)
theorem t709 : Blocks (decode 9 875443210) :=
  leaf 875443210 20406020709070401 (by decide +kernel)
theorem t710 : Blocks (decode 9 555543210) :=
  leaf 555543210 20202020909070401 (by decide +kernel)
theorem t711 : Blocks (decode 9 655543210) :=
  leaf 655543210 20202040909070401 (by decide +kernel)
theorem t712 : Blocks (decode 9 665543210) :=
  leaf 665543210 20202040909070401 (by decide +kernel)
theorem t713 : Blocks (decode 9 765543210) :=
  leaf 765543210 20204040909070401 (by decide +kernel)
theorem t714 : Blocks (decode 9 865543210) :=
  leaf 865543210 20402060909070401 (by decide +kernel)
theorem t715 : Blocks (decode 9 666543210) :=
  leaf 666543210 20204080909070401 (by decide +kernel)
theorem t716 : Blocks (decode 9 766543210) :=
  leaf 766543210 20204080909070401 (by decide +kernel)
theorem t717 : Blocks (decode 9 776543210) :=
  leaf 776543210 20204080909070401 (by decide +kernel)
theorem t718 : Blocks (decode 9 876543210) :=
  leaf 876543210 20406080909070401 (by decide +kernel)
theorem t719 : Blocks (decode 8 0) :=
  grow _ (by decide) (
    each (step 0 876543210 876543210 t0 (by decide +kernel)) (
    each (step 1 876543210 876543210 t1 (by decide +kernel)) (
    each (step 2 876543201 876543201 t1 (by decide +kernel)) (
    each (step 3 876543102 876543021 t1 (by decide +kernel)) (
    each (step 4 876542103 876540321 t1 (by decide +kernel)) (
    each (step 5 876532104 876504321 t1 (by decide +kernel)) (
    each (step 6 876432105 876054321 t1 (by decide +kernel)) (
    each (step 7 875432106 870654321 t1 (by decide +kernel)) (
    each (step 8 865432107 807654321 t1 (by decide +kernel)) (
    empty))))))))))
theorem t720 : Blocks (decode 8 10000000) :=
  grow _ (by decide) (
    each (step 0 786543210 786543210 t1 (by decide +kernel)) (
    each (step 1 876543210 876543210 t2 (by decide +kernel)) (
    each (step 2 876543210 876543210 t3 (by decide +kernel)) (
    each (step 3 876543120 876543120 t3 (by decide +kernel)) (
    each (step 4 876542130 876541320 t3 (by decide +kernel)) (
    each (step 5 876532140 876514320 t3 (by decide +kernel)) (
    each (step 6 876432150 876154320 t3 (by decide +kernel)) (
    each (step 7 875432160 871654320 t3 (by decide +kernel)) (
    each (step 8 876543210 876543210 t4 (by decide +kernel)) (
    empty))))))))))
theorem t721 : Blocks (decode 8 11000000) :=
  grow _ (by decide) (
    each (step 0 768543210 687543210 t2 (by decide +kernel)) (
    each (step 1 876543210 876543210 t5 (by decide +kernel)) (
    each (step 2 876543210 876543210 t6 (by decide +kernel)) (
    each (step 3 876543120 876543120 t6 (by decide +kernel)) (
    each (step 4 876542130 876541320 t6 (by decide +kernel)) (
    each (step 5 876532140 876514320 t6 (by decide +kernel)) (
    each (step 6 876432150 876154320 t6 (by decide +kernel)) (
    each (step 7 876543210 876543210 t7 (by decide +kernel)) (
    each (step 8 867543210 867543210 t7 (by decide +kernel)) (
    empty))))))))))
theorem t722 : Blocks (decode 8 21000000) :=
  grow _ (by decide) (
    each (step 0 768543210 687543210 t3 (by decide +kernel)) (
    each (step 1 786543210 786543210 t6 (by decide +kernel)) (
    each (step 2 687543201 768543201 t6 (by decide +kernel)) (
    each (step 3 876543210 876543210 t8 (by decide +kernel)) (
    each (step 4 876542310 876542310 t8 (by decide +kernel)) (
    each (step 5 876532410 876524310 t8 (by decide +kernel)) (
    each (step 6 876432510 876254310 t8 (by decide +kernel)) (
    each (step 7 876543210 876543210 t9 (by decide +kernel)) (
    each (step 8 867543201 867543201 t9 (by decide +kernel)) (
    empty))))))))))
theorem t723 : Blocks (decode 8 71000000) :=
  grow _ (by decide) (
    each (step 0 768543210 687543210 t4 (by decide +kernel)) (
    each (step 1 786543210 786543210 t7 (by decide +kernel)) (
    each (step 2 786543210 786543210 t9 (by decide +kernel)) (
    each (step 3 786543120 786543120 t9 (by decide +kernel)) (
    each (step 4 786542130 786541320 t9 (by decide +kernel)) (
    each (step 5 786532140 786514320 t9 (by decide +kernel)) (
    each (step 6 786432150 786154320 t9 (by decide +kernel)) (
    each (step 7 876543210 876543210 t10 (by decide +kernel)) (
    each (step 8 876543210 876543210 t11 (by decide +kernel)) (
    empty))))))))))
theorem t724 : Blocks (decode 8 11100000) :=
  grow _ (by decide) (
    each (step 0 765843210 587643210 t5 (by decide +kernel)) (
    each (step 1 876543210 876543210 t12 (by decide +kernel)) (
    each (step 2 876543210 876543210 t13 (by decide +kernel)) (
    each (step 3 876543120 876543120 t13 (by decide +kernel)) (
    each (step 4 876542130 876541320 t13 (by decide +kernel)) (
    each (step 5 876532140 876514320 t13 (by decide +kernel)) (
    each (step 6 876543210 876543210 t14 (by decide +kernel)) (
    each (step 7 875643210 875643210 t14 (by decide +kernel)) (
    each (step 8 865743210 857643210 t14 (by decide +kernel)) (
    empty))))))))))
theorem t725 : Blocks (decode 8 21100000) :=
  grow _ (by decide) (
    each (step 0 765843210 587643210 t6 (by decide +kernel)) (
    each (step 1 786543210 786543210 t13 (by decide +kernel)) (
    each (step 2 876543210 876543210 t15 (by decide +kernel)) (
    each (step 3 876543210 876543210 t16 (by decide +kernel)) (
    each (step 4 876542310 876542310 t16 (by decide +kernel)) (
    each (step 5 876532410 876524310 t16 (by decide +kernel)) (
    each (step 6 876543210 876543210 t17 (by decide +kernel)) (
    each (step 7 875643210 875643210 t17 (by decide +kernel)) (
    each (step 8 865743201 857643201 t21 (by decide +kernel)) (
    empty))))))))))
theorem t726 : Blocks (decode 8 61100000) :=
  grow _ (by decide) (
    each (step 0 765843210 587643210 t7 (by decide +kernel)) (
    each (step 1 786543210 786543210 t14 (by decide +kernel)) (
    each (step 2 786543210 786543210 t17 (by decide +kernel)) (
    each (step 3 786543120 786543120 t17 (by decide +kernel)) (
    each (step 4 786542130 786541320 t17 (by decide +kernel)) (
    each (step 5 786532140 786514320 t17 (by decide +kernel)) (
    each (step 6 876543210 876543210 t18 (by decide +kernel)) (
    each (step 7 876543210 876543210 t19 (by decide +kernel)) (
    each (step 8 876543210 876543210 t20 (by decide +kernel)) (
    empty))))))))))
theorem t727 : Blocks (decode 8 32100000) :=
  grow _ (by decide) (
    each (step 0 765843210 587643210 t8 (by decide +kernel)) (
    each (step 1 768543210 687543210 t16 (by decide +kernel)) (
    each (step 2 758643201 685743201 t16 (by decide +kernel)) (
    each (step 3 658743102 658743021 t16 (by decide +kernel)) (
    each (step 4 876543210 876543210 t22 (by decide +kernel)) (
    each (step 5 876534210 876534210 t22 (by decide +kernel)) (
    each (step 6 876543210 876543210 t23 (by decide +kernel)) (
    each (step 7 875643201 875643201 t23 (by decide +kernel)) (
    each (step 8 865743102 857643021 t23 (by decide +kernel)) (
    empty))))))))))
theorem t728 : Blocks (decode 8 62100000) :=
  grow _ (by decide) (
    each (step 0 765843210 587643210 t9 (by decide +kernel)) (
    each (step 1 768543210 687543210 t17 (by decide +kernel)) (
    each (step 2 786543210 786543210 t21 (by decide +kernel)) (
    each (step 3 786543210 786543210 t23 (by decide +kernel)) (
    each (step 4 786542310 786542310 t23 (by decide +kernel)) (
    each (step 5 786532410 786524310 t23 (by decide +kernel)) (
    each (step 6 876543210 876543210 t24 (by decide +kernel)) (
    each (step 7 876543210 876543210 t25 (by decide +kernel)) (
    each (step 8 876543210 876543210 t26 (by decide +kernel)) (
    empty))))))))))
theorem t729 : Blocks (decode 8 66100000) :=
  grow _ (by decide) (
    each (step 0 765843210 587643210 t10 (by decide +kernel)) (
    each (step 1 768543210 687543210 t18 (by decide +kernel)) (
    each (step 2 768543210 687543210 t24 (by decide +kernel)) (
    each (step 3 768543120 687543120 t24 (by decide +kernel)) (
    each (step 4 768542130 687541320 t24 (by decide +kernel)) (
    each (step 5 768532140 687514320 t24 (by decide +kernel)) (
    each (step 6 876543210 876543210 t27 (by decide +kernel)) (
    each (step 7 876543210 876543210 t28 (by decide +kernel)) (
    each (step 8 867543210 867543210 t28 (by decide +kernel)) (
    empty))))))))))
theorem t730 : Blocks (decode 8 76100000) :=
  grow _ (by decide) (
    each (step 0 765843210 587643210 t11 (by decide +kernel)) (
    each (step 1 768543210 687543210 t20 (by decide +kernel)) (
    each (step 2 768543210 687543210 t26 (by decide +kernel)) (
    each (step 3 768543120 687543120 t26 (by decide +kernel)) (
    each (step 4 768542130 687541320 t26 (by decide +kernel)) (
    each (step 5 768532140 687514320 t26 (by decide +kernel)) (
    each (step 6 786543210 786543210 t28 (by decide +kernel)) (
    each (step 7 876543210 876543210 t29 (by decide +kernel)) (
    each (step 8 876543210 876543210 t30 (by decide +kernel)) (
    empty))))))))))
theorem t731 : Blocks (decode 8 11110000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t12 (by decide +kernel)) (
    each (step 1 876543210 876543210 t31 (by decide +kernel)) (
    each (step 2 876543210 876543210 t32 (by decide +kernel)) (
    each (step 3 876543120 876543120 t32 (by decide +kernel)) (
    each (step 4 876542130 876541320 t32 (by decide +kernel)) (
    each (step 5 876543210 876543210 t33 (by decide +kernel)) (
    each (step 6 876453210 876453210 t33 (by decide +kernel)) (
    each (step 7 875463210 874653210 t33 (by decide +kernel)) (
    each (step 8 865473210 847653210 t33 (by decide +kernel)) (
    empty))))))))))
theorem t732 : Blocks (decode 8 21110000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t13 (by decide +kernel)) (
    each (step 1 786543210 786543210 t32 (by decide +kernel)) (
    each (step 2 876543210 876543210 t34 (by decide +kernel)) (
    each (step 3 876543210 876543210 t35 (by decide +kernel)) (
    each (step 4 876542310 876542310 t35 (by decide +kernel)) (
    each (step 5 876543210 876543210 t36 (by decide +kernel)) (
    each (step 6 876453210 876453210 t36 (by decide +kernel)) (
    each (step 7 875463210 874653210 t36 (by decide +kernel)) (
    each (step 8 876543210 876543210 t37 (by decide +kernel)) (
    empty))))))))))
theorem t733 : Blocks (decode 8 51110000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t14 (by decide +kernel)) (
    each (step 1 786543210 786543210 t33 (by decide +kernel)) (
    each (step 2 786543210 786543210 t36 (by decide +kernel)) (
    each (step 3 786543120 786543120 t36 (by decide +kernel)) (
    each (step 4 786542130 786541320 t36 (by decide +kernel)) (
    each (step 5 876543210 876543210 t38 (by decide +kernel)) (
    each (step 6 876543210 876543210 t39 (by decide +kernel)) (
    each (step 7 875643210 875643210 t39 (by decide +kernel)) (
    each (step 8 876543210 876543210 t40 (by decide +kernel)) (
    empty))))))))))
theorem t734 : Blocks (decode 8 22110000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t15 (by decide +kernel)) (
    each (step 1 768543210 687543210 t34 (by decide +kernel)) (
    each (step 2 548763201 654873201 t34 (by decide +kernel)) (
    each (step 3 876543210 876543210 t41 (by decide +kernel)) (
    each (step 4 876542310 876542310 t41 (by decide +kernel)) (
    each (step 5 876543210 876543210 t42 (by decide +kernel)) (
    each (step 6 876453210 876453210 t42 (by decide +kernel)) (
    each (step 7 854763201 854763201 t42 (by decide +kernel)) (
    each (step 8 854673201 845763201 t42 (by decide +kernel)) (
    empty))))))))))
theorem t735 : Blocks (decode 8 32110000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t16 (by decide +kernel)) (
    each (step 1 768543210 687543210 t35 (by decide +kernel)) (
    each (step 2 786543210 786543210 t41 (by decide +kernel)) (
    each (step 3 687543120 768543120 t41 (by decide +kernel)) (
    each (step 4 876543210 876543210 t43 (by decide +kernel)) (
    each (step 5 876543210 876543210 t44 (by decide +kernel)) (
    each (step 6 876453210 876453210 t44 (by decide +kernel)) (
    each (step 7 875463201 874653201 t55 (by decide +kernel)) (
    each (step 8 865473102 847653021 t55 (by decide +kernel)) (
    empty))))))))))
theorem t736 : Blocks (decode 8 52110000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t17 (by decide +kernel)) (
    each (step 1 768543210 687543210 t36 (by decide +kernel)) (
    each (step 2 786543210 786543210 t42 (by decide +kernel)) (
    each (step 3 786543210 786543210 t44 (by decide +kernel)) (
    each (step 4 786542310 786542310 t44 (by decide +kernel)) (
    each (step 5 876543210 876543210 t45 (by decide +kernel)) (
    each (step 6 876543210 876543210 t46 (by decide +kernel)) (
    each (step 7 876543210 876543210 t47 (by decide +kernel)) (
    each (step 8 876543210 876543210 t48 (by decide +kernel)) (
    empty))))))))))
theorem t737 : Blocks (decode 8 55110000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t18 (by decide +kernel)) (
    each (step 1 768543210 687543210 t38 (by decide +kernel)) (
    each (step 2 768543210 687543210 t45 (by decide +kernel)) (
    each (step 3 768543120 687543120 t45 (by decide +kernel)) (
    each (step 4 768542130 687541320 t45 (by decide +kernel)) (
    each (step 5 876543210 876543210 t49 (by decide +kernel)) (
    each (step 6 876543210 876543210 t50 (by decide +kernel)) (
    each (step 7 876543210 876543210 t51 (by decide +kernel)) (
    each (step 8 867543210 867543210 t51 (by decide +kernel)) (
    empty))))))))))
theorem t738 : Blocks (decode 8 65110000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t19 (by decide +kernel)) (
    each (step 1 768543210 687543210 t39 (by decide +kernel)) (
    each (step 2 768543210 687543210 t46 (by decide +kernel)) (
    each (step 3 768543120 687543120 t46 (by decide +kernel)) (
    each (step 4 768542130 687541320 t46 (by decide +kernel)) (
    each (step 5 786543210 786543210 t50 (by decide +kernel)) (
    each (step 6 687453210 768453210 t50 (by decide +kernel)) (
    each (step 7 876543210 876543210 t52 (by decide +kernel)) (
    each (step 8 867453210 867453210 t52 (by decide +kernel)) (
    empty))))))))))
theorem t739 : Blocks (decode 8 75110000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t20 (by decide +kernel)) (
    each (step 1 768543210 687543210 t40 (by decide +kernel)) (
    each (step 2 768543210 687543210 t48 (by decide +kernel)) (
    each (step 3 768543120 687543120 t48 (by decide +kernel)) (
    each (step 4 768542130 687541320 t48 (by decide +kernel)) (
    each (step 5 786543210 786543210 t51 (by decide +kernel)) (
    each (step 6 786543210 786543210 t52 (by decide +kernel)) (
    each (step 7 876543210 876543210 t53 (by decide +kernel)) (
    each (step 8 876543210 876543210 t54 (by decide +kernel)) (
    empty))))))))))
theorem t740 : Blocks (decode 8 52210000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t21 (by decide +kernel)) (
    each (step 1 765843210 587643210 t42 (by decide +kernel)) (
    each (step 2 748653201 685473201 t37 (by decide +kernel)) (
    each (step 3 786543210 786543210 t55 (by decide +kernel)) (
    each (step 4 786542310 786542310 t55 (by decide +kernel)) (
    each (step 5 876543210 876543210 t56 (by decide +kernel)) (
    each (step 6 784653201 785463201 t47 (by decide +kernel)) (
    each (step 7 784563201 784563201 t47 (by decide +kernel)) (
    each (step 8 876543210 876543210 t57 (by decide +kernel)) (
    empty))))))))))
theorem t741 : Blocks (decode 8 43210000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t22 (by decide +kernel)) (
    each (step 1 765843210 587643210 t43 (by decide +kernel)) (
    each (step 2 764853201 587463201 t43 (by decide +kernel)) (
    each (step 3 754863102 584763021 t43 (by decide +kernel)) (
    each (step 4 654872103 548760321 t43 (by decide +kernel)) (
    each (step 5 876543210 876543210 t58 (by decide +kernel)) (
    each (step 6 876453201 876453201 t58 (by decide +kernel)) (
    each (step 7 875463102 874653021 t58 (by decide +kernel)) (
    each (step 8 865472103 847650321 t58 (by decide +kernel)) (
    empty))))))))))
theorem t742 : Blocks (decode 8 53210000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t23 (by decide +kernel)) (
    each (step 1 765843210 587643210 t44 (by decide +kernel)) (
    each (step 2 768543210 687543210 t55 (by decide +kernel)) (
    each (step 3 758643120 685743120 t55 (by decide +kernel)) (
    each (step 4 786543210 786543210 t58 (by decide +kernel)) (
    each (step 5 876543210 876543210 t59 (by decide +kernel)) (
    each (step 6 876543210 876543210 t60 (by decide +kernel)) (
    each (step 7 875643120 875643120 t60 (by decide +kernel)) (
    each (step 8 876543210 876543210 t61 (by decide +kernel)) (
    empty))))))))))
theorem t743 : Blocks (decode 8 55210000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t24 (by decide +kernel)) (
    each (step 1 765843210 587643210 t45 (by decide +kernel)) (
    each (step 2 768543210 687543210 t56 (by decide +kernel)) (
    each (step 3 768543210 687543210 t59 (by decide +kernel)) (
    each (step 4 768542310 687542310 t59 (by decide +kernel)) (
    each (step 5 876543210 876543210 t62 (by decide +kernel)) (
    each (step 6 876543210 876543210 t63 (by decide +kernel)) (
    each (step 7 876543210 876543210 t64 (by decide +kernel)) (
    each (step 8 867543210 867543210 t64 (by decide +kernel)) (
    empty))))))))))
theorem t744 : Blocks (decode 8 65210000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t25 (by decide +kernel)) (
    each (step 1 765843210 587643210 t47 (by decide +kernel)) (
    each (step 2 674853201 578463201 t47 (by decide +kernel)) (
    each (step 3 768543210 687543210 t60 (by decide +kernel)) (
    each (step 4 768542310 687542310 t60 (by decide +kernel)) (
    each (step 5 786543210 786543210 t63 (by decide +kernel)) (
    each (step 6 687453201 768453201 t63 (by decide +kernel)) (
    each (step 7 876543210 876543210 t65 (by decide +kernel)) (
    each (step 8 867453201 867453201 t65 (by decide +kernel)) (
    empty))))))))))
theorem t745 : Blocks (decode 8 75210000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t26 (by decide +kernel)) (
    each (step 1 765843210 587643210 t48 (by decide +kernel)) (
    each (step 2 768543210 687543210 t57 (by decide +kernel)) (
    each (step 3 768543210 687543210 t61 (by decide +kernel)) (
    each (step 4 768542310 687542310 t61 (by decide +kernel)) (
    each (step 5 786543210 786543210 t64 (by decide +kernel)) (
    each (step 6 786543210 786543210 t65 (by decide +kernel)) (
    each (step 7 876543210 876543210 t66 (by decide +kernel)) (
    each (step 8 876543210 876543210 t67 (by decide +kernel)) (
    empty))))))))))
theorem t746 : Blocks (decode 8 55510000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t27 (by decide +kernel)) (
    each (step 1 765843210 587643210 t49 (by decide +kernel)) (
    each (step 2 765843210 587643210 t62 (by decide +kernel)) (
    each (step 3 765843120 587643120 t62 (by decide +kernel)) (
    each (step 4 765842130 587641320 t62 (by decide +kernel)) (
    each (step 5 876543210 876543210 t68 (by decide +kernel)) (
    each (step 6 876543210 876543210 t69 (by decide +kernel)) (
    each (step 7 875643210 875643210 t69 (by decide +kernel)) (
    each (step 8 865743210 857643210 t69 (by decide +kernel)) (
    empty))))))))))
theorem t747 : Blocks (decode 8 65510000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t28 (by decide +kernel)) (
    each (step 1 765843210 587643210 t51 (by decide +kernel)) (
    each (step 2 765843210 587643210 t64 (by decide +kernel)) (
    each (step 3 765843120 587643120 t64 (by decide +kernel)) (
    each (step 4 765842130 587641320 t64 (by decide +kernel)) (
    each (step 5 786543210 786543210 t69 (by decide +kernel)) (
    each (step 6 876543210 876543210 t70 (by decide +kernel)) (
    each (step 7 876543210 876543210 t71 (by decide +kernel)) (
    each (step 8 876543210 876543210 t72 (by decide +kernel)) (
    empty))))))))))
theorem t748 : Blocks (decode 8 66510000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t29 (by decide +kernel)) (
    each (step 1 765843210 587643210 t53 (by decide +kernel)) (
    each (step 2 765843210 587643210 t66 (by decide +kernel)) (
    each (step 3 765843120 587643120 t66 (by decide +kernel)) (
    each (step 4 765842130 587641320 t66 (by decide +kernel)) (
    each (step 5 768543210 687543210 t70 (by decide +kernel)) (
    each (step 6 876543210 876543210 t73 (by decide +kernel)) (
    each (step 7 876543210 876543210 t74 (by decide +kernel)) (
    each (step 8 867543210 867543210 t74 (by decide +kernel)) (
    empty))))))))))
theorem t749 : Blocks (decode 8 76510000) :=
  grow _ (by decide) (
    each (step 0 765483210 487653210 t30 (by decide +kernel)) (
    each (step 1 765843210 587643210 t54 (by decide +kernel)) (
    each (step 2 765843210 587643210 t67 (by decide +kernel)) (
    each (step 3 765843120 587643120 t67 (by decide +kernel)) (
    each (step 4 765842130 587641320 t67 (by decide +kernel)) (
    each (step 5 768543210 687543210 t72 (by decide +kernel)) (
    each (step 6 786543210 786543210 t74 (by decide +kernel)) (
    each (step 7 876543210 876543210 t75 (by decide +kernel)) (
    each (step 8 876543210 876543210 t76 (by decide +kernel)) (
    empty))))))))))
theorem t750 : Blocks (decode 8 11111000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t31 (by decide +kernel)) (
    each (step 1 876543210 876543210 t77 (by decide +kernel)) (
    each (step 2 876543210 876543210 t78 (by decide +kernel)) (
    each (step 3 876543120 876543120 t78 (by decide +kernel)) (
    each (step 4 876543210 876543210 t79 (by decide +kernel)) (
    each (step 5 876534210 876534210 t79 (by decide +kernel)) (
    each (step 6 876435210 876354210 t79 (by decide +kernel)) (
    each (step 7 875436210 873654210 t79 (by decide +kernel)) (
    each (step 8 865437210 837654210 t79 (by decide +kernel)) (
    empty))))))))))
theorem t751 : Blocks (decode 8 21111000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t32 (by decide +kernel)) (
    each (step 1 786543210 786543210 t78 (by decide +kernel)) (
    each (step 2 876543210 876543210 t80 (by decide +kernel)) (
    each (step 3 876543210 876543210 t81 (by decide +kernel)) (
    each (step 4 876543210 876543210 t82 (by decide +kernel)) (
    each (step 5 876534210 876534210 t82 (by decide +kernel)) (
    each (step 6 876435210 876354210 t82 (by decide +kernel)) (
    each (step 7 875436210 873654210 t82 (by decide +kernel)) (
    each (step 8 876543210 876543210 t83 (by decide +kernel)) (
    empty))))))))))
theorem t752 : Blocks (decode 8 41111000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t33 (by decide +kernel)) (
    each (step 1 786543210 786543210 t79 (by decide +kernel)) (
    each (step 2 786543210 786543210 t82 (by decide +kernel)) (
    each (step 3 786543120 786543120 t82 (by decide +kernel)) (
    each (step 4 876543210 876543210 t84 (by decide +kernel)) (
    each (step 5 876543210 876543210 t85 (by decide +kernel)) (
    each (step 6 876453210 876453210 t85 (by decide +kernel)) (
    each (step 7 875463210 874653210 t85 (by decide +kernel)) (
    each (step 8 876543210 876543210 t86 (by decide +kernel)) (
    empty))))))))))
theorem t753 : Blocks (decode 8 22111000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t34 (by decide +kernel)) (
    each (step 1 768543210 687543210 t80 (by decide +kernel)) (
    each (step 2 876543210 876543210 t87 (by decide +kernel)) (
    each (step 3 876543210 876543210 t88 (by decide +kernel)) (
    each (step 4 876543210 876543210 t89 (by decide +kernel)) (
    each (step 5 876534210 876534210 t89 (by decide +kernel)) (
    each (step 6 876435210 876354210 t89 (by decide +kernel)) (
    each (step 7 854376201 843765201 t103 (by decide +kernel)) (
    each (step 8 854367201 834765201 t103 (by decide +kernel)) (
    empty))))))))))
theorem t754 : Blocks (decode 8 32111000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t35 (by decide +kernel)) (
    each (step 1 768543210 687543210 t81 (by decide +kernel)) (
    each (step 2 786543210 786543210 t88 (by decide +kernel)) (
    each (step 3 687543120 768543120 t88 (by decide +kernel)) (
    each (step 4 876543210 876543210 t90 (by decide +kernel)) (
    each (step 5 876534210 876534210 t90 (by decide +kernel)) (
    each (step 6 876435210 876354210 t90 (by decide +kernel)) (
    each (step 7 876543210 876543210 t91 (by decide +kernel)) (
    each (step 8 867543120 867543120 t91 (by decide +kernel)) (
    empty))))))))))
theorem t755 : Blocks (decode 8 42111000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t36 (by decide +kernel)) (
    each (step 1 768543210 687543210 t82 (by decide +kernel)) (
    each (step 2 786543210 786543210 t89 (by decide +kernel)) (
    each (step 3 786543210 786543210 t90 (by decide +kernel)) (
    each (step 4 876543210 876543210 t92 (by decide +kernel)) (
    each (step 5 876543210 876543210 t93 (by decide +kernel)) (
    each (step 6 876453210 876453210 t93 (by decide +kernel)) (
    each (step 7 876543210 876543210 t94 (by decide +kernel)) (
    each (step 8 876543210 876543210 t95 (by decide +kernel)) (
    empty))))))))))
theorem t756 : Blocks (decode 8 72111000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t37 (by decide +kernel)) (
    each (step 1 768543210 687543210 t83 (by decide +kernel)) (
    each (step 2 754386201 483765201 t103 (by decide +kernel)) (
    each (step 3 786543210 786543210 t91 (by decide +kernel)) (
    each (step 4 786543210 786543210 t94 (by decide +kernel)) (
    each (step 5 786534210 786534210 t94 (by decide +kernel)) (
    each (step 6 786435210 786354210 t94 (by decide +kernel)) (
    each (step 7 875436201 873654201 t139 (by decide +kernel)) (
    each (step 8 875436201 873654201 t140 (by decide +kernel)) (
    empty))))))))))
theorem t757 : Blocks (decode 8 44111000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t38 (by decide +kernel)) (
    each (step 1 768543210 687543210 t84 (by decide +kernel)) (
    each (step 2 768543210 687543210 t92 (by decide +kernel)) (
    each (step 3 768543120 687543120 t92 (by decide +kernel)) (
    each (step 4 876543210 876543210 t96 (by decide +kernel)) (
    each (step 5 876543210 876543210 t97 (by decide +kernel)) (
    each (step 6 876453210 876453210 t97 (by decide +kernel)) (
    each (step 7 876543210 876543210 t98 (by decide +kernel)) (
    each (step 8 867543210 867543210 t98 (by decide +kernel)) (
    empty))))))))))
theorem t758 : Blocks (decode 8 54111000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t39 (by decide +kernel)) (
    each (step 1 768543210 687543210 t85 (by decide +kernel)) (
    each (step 2 768543210 687543210 t93 (by decide +kernel)) (
    each (step 3 768543120 687543120 t93 (by decide +kernel)) (
    each (step 4 786543210 786543210 t97 (by decide +kernel)) (
    each (step 5 687534210 768534210 t97 (by decide +kernel)) (
    each (step 6 876543210 876543210 t99 (by decide +kernel)) (
    each (step 7 876543210 876543210 t100 (by decide +kernel)) (
    each (step 8 867534210 867534210 t100 (by decide +kernel)) (
    empty))))))))))
theorem t759 : Blocks (decode 8 74111000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t40 (by decide +kernel)) (
    each (step 1 768543210 687543210 t86 (by decide +kernel)) (
    each (step 2 768543210 687543210 t95 (by decide +kernel)) (
    each (step 3 768543120 687543120 t95 (by decide +kernel)) (
    each (step 4 786543210 786543210 t98 (by decide +kernel)) (
    each (step 5 786543210 786543210 t100 (by decide +kernel)) (
    each (step 6 786453210 786453210 t100 (by decide +kernel)) (
    each (step 7 876543210 876543210 t101 (by decide +kernel)) (
    each (step 8 876543210 876543210 t102 (by decide +kernel)) (
    empty))))))))))
theorem t760 : Blocks (decode 8 32211000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t41 (by decide +kernel)) (
    each (step 1 765843210 587643210 t88 (by decide +kernel)) (
    each (step 2 743865201 584376201 t88 (by decide +kernel)) (
    each (step 3 876543210 876543210 t104 (by decide +kernel)) (
    each (step 4 876543210 876543210 t105 (by decide +kernel)) (
    each (step 5 876534210 876534210 t105 (by decide +kernel)) (
    each (step 6 874365201 874365201 t105 (by decide +kernel)) (
    each (step 7 874356201 873465201 t105 (by decide +kernel)) (
    each (step 8 865437102 837654021 t141 (by decide +kernel)) (
    empty))))))))))
theorem t761 : Blocks (decode 8 42211000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t42 (by decide +kernel)) (
    each (step 1 765843210 587643210 t89 (by decide +kernel)) (
    each (step 2 786543210 786543210 t103 (by decide +kernel)) (
    each (step 3 786543210 786543210 t105 (by decide +kernel)) (
    each (step 4 876543210 876543210 t106 (by decide +kernel)) (
    each (step 5 876543210 876543210 t107 (by decide +kernel)) (
    each (step 6 876543210 876543210 t108 (by decide +kernel)) (
    each (step 7 875643210 875643210 t108 (by decide +kernel)) (
    each (step 8 876543210 876543210 t109 (by decide +kernel)) (
    empty))))))))))
theorem t762 : Blocks (decode 8 43211000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t44 (by decide +kernel)) (
    each (step 1 765843210 587643210 t90 (by decide +kernel)) (
    each (step 2 768543210 687543210 t105 (by decide +kernel)) (
    each (step 3 758643120 685743120 t105 (by decide +kernel)) (
    each (step 4 876543210 876543210 t110 (by decide +kernel)) (
    each (step 5 876543210 876543210 t111 (by decide +kernel)) (
    each (step 6 876543210 876543210 t112 (by decide +kernel)) (
    each (step 7 875643120 875643120 t112 (by decide +kernel)) (
    each (step 8 876543210 876543210 t113 (by decide +kernel)) (
    empty))))))))))
theorem t763 : Blocks (decode 8 44211000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t45 (by decide +kernel)) (
    each (step 1 765843210 587643210 t92 (by decide +kernel)) (
    each (step 2 768543210 687543210 t106 (by decide +kernel)) (
    each (step 3 768543210 687543210 t110 (by decide +kernel)) (
    each (step 4 876543210 876543210 t114 (by decide +kernel)) (
    each (step 5 876543210 876543210 t115 (by decide +kernel)) (
    each (step 6 876543210 876543210 t116 (by decide +kernel)) (
    each (step 7 876543210 876543210 t117 (by decide +kernel)) (
    each (step 8 867543210 867543210 t117 (by decide +kernel)) (
    empty))))))))))
theorem t764 : Blocks (decode 8 54211000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t46 (by decide +kernel)) (
    each (step 1 765843210 587643210 t93 (by decide +kernel)) (
    each (step 2 768543210 687543210 t107 (by decide +kernel)) (
    each (step 3 768543210 687543210 t111 (by decide +kernel)) (
    each (step 4 786543210 786543210 t115 (by decide +kernel)) (
    each (step 5 687534210 768534210 t115 (by decide +kernel)) (
    each (step 6 876543210 876543210 t118 (by decide +kernel)) (
    each (step 7 876543210 876543210 t119 (by decide +kernel)) (
    each (step 8 867534210 867534210 t119 (by decide +kernel)) (
    empty))))))))))
theorem t765 : Blocks (decode 8 64211000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t47 (by decide +kernel)) (
    each (step 1 765843210 587643210 t94 (by decide +kernel)) (
    each (step 2 768543210 687543210 t108 (by decide +kernel)) (
    each (step 3 768543210 687543210 t112 (by decide +kernel)) (
    each (step 4 786543210 786543210 t116 (by decide +kernel)) (
    each (step 5 786543210 786543210 t118 (by decide +kernel)) (
    each (step 6 687435201 768354201 t145 (by decide +kernel)) (
    each (step 7 876543210 876543210 t120 (by decide +kernel)) (
    each (step 8 867435201 867354201 t147 (by decide +kernel)) (
    empty))))))))))
theorem t766 : Blocks (decode 8 74211000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t48 (by decide +kernel)) (
    each (step 1 765843210 587643210 t95 (by decide +kernel)) (
    each (step 2 768543210 687543210 t109 (by decide +kernel)) (
    each (step 3 768543210 687543210 t113 (by decide +kernel)) (
    each (step 4 786543210 786543210 t117 (by decide +kernel)) (
    each (step 5 786543210 786543210 t119 (by decide +kernel)) (
    each (step 6 786543210 786543210 t120 (by decide +kernel)) (
    each (step 7 876543210 876543210 t121 (by decide +kernel)) (
    each (step 8 876543210 876543210 t122 (by decide +kernel)) (
    empty))))))))))
theorem t767 : Blocks (decode 8 44411000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t49 (by decide +kernel)) (
    each (step 1 765843210 587643210 t96 (by decide +kernel)) (
    each (step 2 765843210 587643210 t114 (by decide +kernel)) (
    each (step 3 765843120 587643120 t114 (by decide +kernel)) (
    each (step 4 876543210 876543210 t123 (by decide +kernel)) (
    each (step 5 876543210 876543210 t124 (by decide +kernel)) (
    each (step 6 876543210 876543210 t125 (by decide +kernel)) (
    each (step 7 875643210 875643210 t125 (by decide +kernel)) (
    each (step 8 865743210 857643210 t125 (by decide +kernel)) (
    empty))))))))))
theorem t768 : Blocks (decode 8 54411000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t50 (by decide +kernel)) (
    each (step 1 765843210 587643210 t97 (by decide +kernel)) (
    each (step 2 765843210 587643210 t115 (by decide +kernel)) (
    each (step 3 765843120 587643120 t115 (by decide +kernel)) (
    each (step 4 786543210 786543210 t124 (by decide +kernel)) (
    each (step 5 876543210 876543210 t126 (by decide +kernel)) (
    each (step 6 876543210 876543210 t127 (by decide +kernel)) (
    each (step 7 875643210 875643210 t127 (by decide +kernel)) (
    each (step 8 865734210 857634210 t131 (by decide +kernel)) (
    empty))))))))))
theorem t769 : Blocks (decode 8 64411000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t51 (by decide +kernel)) (
    each (step 1 765843210 587643210 t98 (by decide +kernel)) (
    each (step 2 765843210 587643210 t117 (by decide +kernel)) (
    each (step 3 765843120 587643120 t117 (by decide +kernel)) (
    each (step 4 786543210 786543210 t125 (by decide +kernel)) (
    each (step 5 786543210 786543210 t127 (by decide +kernel)) (
    each (step 6 876543210 876543210 t128 (by decide +kernel)) (
    each (step 7 876543210 876543210 t129 (by decide +kernel)) (
    each (step 8 876543210 876543210 t130 (by decide +kernel)) (
    empty))))))))))
theorem t770 : Blocks (decode 8 65411000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t52 (by decide +kernel)) (
    each (step 1 765843210 587643210 t100 (by decide +kernel)) (
    each (step 2 765843210 587643210 t119 (by decide +kernel)) (
    each (step 3 765843120 587643120 t119 (by decide +kernel)) (
    each (step 4 768543210 687543210 t127 (by decide +kernel)) (
    each (step 5 786543210 786543210 t131 (by decide +kernel)) (
    each (step 6 876543210 876543210 t132 (by decide +kernel)) (
    each (step 7 876543210 876543210 t133 (by decide +kernel)) (
    each (step 8 876543210 876543210 t134 (by decide +kernel)) (
    empty))))))))))
theorem t771 : Blocks (decode 8 66411000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t53 (by decide +kernel)) (
    each (step 1 765843210 587643210 t101 (by decide +kernel)) (
    each (step 2 765843210 587643210 t121 (by decide +kernel)) (
    each (step 3 765843120 587643120 t121 (by decide +kernel)) (
    each (step 4 768543210 687543210 t128 (by decide +kernel)) (
    each (step 5 768543210 687543210 t132 (by decide +kernel)) (
    each (step 6 876543210 876543210 t135 (by decide +kernel)) (
    each (step 7 876543210 876543210 t136 (by decide +kernel)) (
    each (step 8 867543210 867543210 t136 (by decide +kernel)) (
    empty))))))))))
theorem t772 : Blocks (decode 8 76411000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t54 (by decide +kernel)) (
    each (step 1 765843210 587643210 t102 (by decide +kernel)) (
    each (step 2 765843210 587643210 t122 (by decide +kernel)) (
    each (step 3 765843120 587643120 t122 (by decide +kernel)) (
    each (step 4 768543210 687543210 t130 (by decide +kernel)) (
    each (step 5 768543210 687543210 t134 (by decide +kernel)) (
    each (step 6 786543210 786543210 t136 (by decide +kernel)) (
    each (step 7 876543210 876543210 t137 (by decide +kernel)) (
    each (step 8 876543210 876543210 t138 (by decide +kernel)) (
    empty))))))))))
theorem t773 : Blocks (decode 8 43221000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t55 (by decide +kernel)) (
    each (step 1 765483210 487653210 t105 (by decide +kernel)) (
    each (step 2 763854201 587436201 t91 (by decide +kernel)) (
    each (step 3 786543210 786543210 t141 (by decide +kernel)) (
    each (step 4 876543210 876543210 t142 (by decide +kernel)) (
    each (step 5 786354201 786435201 t112 (by decide +kernel)) (
    each (step 6 786345201 786345201 t112 (by decide +kernel)) (
    each (step 7 875463120 874653120 t150 (by decide +kernel)) (
    each (step 8 876543210 876543210 t143 (by decide +kernel)) (
    empty))))))))))
theorem t774 : Blocks (decode 8 44221000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t56 (by decide +kernel)) (
    each (step 1 765483210 487653210 t106 (by decide +kernel)) (
    each (step 2 768543210 687543210 t139 (by decide +kernel)) (
    each (step 3 768543210 687543210 t142 (by decide +kernel)) (
    each (step 4 876543210 876543210 t144 (by decide +kernel)) (
    each (step 5 876543210 876543210 t145 (by decide +kernel)) (
    each (step 6 876453210 876453210 t145 (by decide +kernel)) (
    each (step 7 876543210 876543210 t146 (by decide +kernel)) (
    each (step 8 867543210 867543210 t146 (by decide +kernel)) (
    empty))))))))))
theorem t775 : Blocks (decode 8 74221000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t57 (by decide +kernel)) (
    each (step 1 765483210 487653210 t109 (by decide +kernel)) (
    each (step 2 768543210 687543210 t140 (by decide +kernel)) (
    each (step 3 768543210 687543210 t143 (by decide +kernel)) (
    each (step 4 786543210 786543210 t146 (by decide +kernel)) (
    each (step 5 786543210 786543210 t147 (by decide +kernel)) (
    each (step 6 786453210 786453210 t147 (by decide +kernel)) (
    each (step 7 876543210 876543210 t148 (by decide +kernel)) (
    each (step 8 876543210 876543210 t149 (by decide +kernel)) (
    empty))))))))))
theorem t776 : Blocks (decode 8 44321000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t59 (by decide +kernel)) (
    each (step 1 765483210 487653210 t110 (by decide +kernel)) (
    each (step 2 765843210 587643210 t142 (by decide +kernel)) (
    each (step 3 764853120 587463120 t142 (by decide +kernel)) (
    each (step 4 876543210 876543210 t151 (by decide +kernel)) (
    each (step 5 876543210 876543210 t152 (by decide +kernel)) (
    each (step 6 876453120 876453120 t152 (by decide +kernel)) (
    each (step 7 876543210 876543210 t153 (by decide +kernel)) (
    each (step 8 867543210 867543210 t153 (by decide +kernel)) (
    empty))))))))))
theorem t777 : Blocks (decode 8 54321000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t60 (by decide +kernel)) (
    each (step 1 765483210 487653210 t112 (by decide +kernel)) (
    each (step 2 675384201 478635201 t112 (by decide +kernel)) (
    each (step 3 768543210 687543210 t150 (by decide +kernel)) (
    each (step 4 786543210 786543210 t152 (by decide +kernel)) (
    each (step 5 687534201 768534201 t152 (by decide +kernel)) (
    each (step 6 876543210 876543210 t154 (by decide +kernel)) (
    each (step 7 876543210 876543210 t155 (by decide +kernel)) (
    each (step 8 867534201 867534201 t155 (by decide +kernel)) (
    empty))))))))))
theorem t778 : Blocks (decode 8 74321000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t61 (by decide +kernel)) (
    each (step 1 765483210 487653210 t113 (by decide +kernel)) (
    each (step 2 765843210 587643210 t143 (by decide +kernel)) (
    each (step 3 764853120 587463120 t143 (by decide +kernel)) (
    each (step 4 786543210 786543210 t153 (by decide +kernel)) (
    each (step 5 786543210 786543210 t155 (by decide +kernel)) (
    each (step 6 786453120 786453120 t155 (by decide +kernel)) (
    each (step 7 876543210 876543210 t156 (by decide +kernel)) (
    each (step 8 876543210 876543210 t157 (by decide +kernel)) (
    empty))))))))))
theorem t779 : Blocks (decode 8 44421000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t62 (by decide +kernel)) (
    each (step 1 765483210 487653210 t114 (by decide +kernel)) (
    each (step 2 765843210 587643210 t144 (by decide +kernel)) (
    each (step 3 765843210 587643210 t151 (by decide +kernel)) (
    each (step 4 876543210 876543210 t158 (by decide +kernel)) (
    each (step 5 876543210 876543210 t159 (by decide +kernel)) (
    each (step 6 876543210 876543210 t160 (by decide +kernel)) (
    each (step 7 875643210 875643210 t160 (by decide +kernel)) (
    each (step 8 865743210 857643210 t160 (by decide +kernel)) (
    empty))))))))))
theorem t780 : Blocks (decode 8 54421000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t63 (by decide +kernel)) (
    each (step 1 765483210 487653210 t116 (by decide +kernel)) (
    each (step 2 765843210 587643210 t145 (by decide +kernel)) (
    each (step 3 765843210 587643210 t152 (by decide +kernel)) (
    each (step 4 786543210 786543210 t159 (by decide +kernel)) (
    each (step 5 876543210 876543210 t161 (by decide +kernel)) (
    each (step 6 876543210 876543210 t162 (by decide +kernel)) (
    each (step 7 875643210 875643210 t162 (by decide +kernel)) (
    each (step 8 865734201 857634201 t166 (by decide +kernel)) (
    empty))))))))))
theorem t781 : Blocks (decode 8 64421000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t64 (by decide +kernel)) (
    each (step 1 765483210 487653210 t117 (by decide +kernel)) (
    each (step 2 765843210 587643210 t146 (by decide +kernel)) (
    each (step 3 765843210 587643210 t153 (by decide +kernel)) (
    each (step 4 786543210 786543210 t160 (by decide +kernel)) (
    each (step 5 786543210 786543210 t162 (by decide +kernel)) (
    each (step 6 876543210 876543210 t163 (by decide +kernel)) (
    each (step 7 876543210 876543210 t164 (by decide +kernel)) (
    each (step 8 876543210 876543210 t165 (by decide +kernel)) (
    empty))))))))))
theorem t782 : Blocks (decode 8 65421000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t65 (by decide +kernel)) (
    each (step 1 765483210 487653210 t120 (by decide +kernel)) (
    each (step 2 765843210 587643210 t147 (by decide +kernel)) (
    each (step 3 765843210 587643210 t155 (by decide +kernel)) (
    each (step 4 768543210 687543210 t162 (by decide +kernel)) (
    each (step 5 786543210 786543210 t166 (by decide +kernel)) (
    each (step 6 876543210 876543210 t167 (by decide +kernel)) (
    each (step 7 876543210 876543210 t168 (by decide +kernel)) (
    each (step 8 876543210 876543210 t169 (by decide +kernel)) (
    empty))))))))))
theorem t783 : Blocks (decode 8 66421000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t66 (by decide +kernel)) (
    each (step 1 765483210 487653210 t121 (by decide +kernel)) (
    each (step 2 765843210 587643210 t148 (by decide +kernel)) (
    each (step 3 765843210 587643210 t156 (by decide +kernel)) (
    each (step 4 768543210 687543210 t163 (by decide +kernel)) (
    each (step 5 768543210 687543210 t167 (by decide +kernel)) (
    each (step 6 876543210 876543210 t170 (by decide +kernel)) (
    each (step 7 876543210 876543210 t171 (by decide +kernel)) (
    each (step 8 867543210 867543210 t171 (by decide +kernel)) (
    empty))))))))))
theorem t784 : Blocks (decode 8 76421000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t67 (by decide +kernel)) (
    each (step 1 765483210 487653210 t122 (by decide +kernel)) (
    each (step 2 765843210 587643210 t149 (by decide +kernel)) (
    each (step 3 765843210 587643210 t157 (by decide +kernel)) (
    each (step 4 768543210 687543210 t165 (by decide +kernel)) (
    each (step 5 768543210 687543210 t169 (by decide +kernel)) (
    each (step 6 786543210 786543210 t171 (by decide +kernel)) (
    each (step 7 876543210 876543210 t172 (by decide +kernel)) (
    each (step 8 876543210 876543210 t173 (by decide +kernel)) (
    empty))))))))))
theorem t785 : Blocks (decode 8 44441000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t68 (by decide +kernel)) (
    each (step 1 765483210 487653210 t123 (by decide +kernel)) (
    each (step 2 765483210 487653210 t158 (by decide +kernel)) (
    each (step 3 765483120 487653120 t158 (by decide +kernel)) (
    each (step 4 876543210 876543210 t174 (by decide +kernel)) (
    each (step 5 876543210 876543210 t175 (by decide +kernel)) (
    each (step 6 876453210 876453210 t175 (by decide +kernel)) (
    each (step 7 875463210 874653210 t175 (by decide +kernel)) (
    each (step 8 865473210 847653210 t175 (by decide +kernel)) (
    empty))))))))))
theorem t786 : Blocks (decode 8 54441000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t69 (by decide +kernel)) (
    each (step 1 765483210 487653210 t125 (by decide +kernel)) (
    each (step 2 765483210 487653210 t160 (by decide +kernel)) (
    each (step 3 765483120 487653120 t160 (by decide +kernel)) (
    each (step 4 786543210 786543210 t175 (by decide +kernel)) (
    each (step 5 876543210 876543210 t176 (by decide +kernel)) (
    each (step 6 876543210 876543210 t177 (by decide +kernel)) (
    each (step 7 875643210 875643210 t177 (by decide +kernel)) (
    each (step 8 876543210 876543210 t178 (by decide +kernel)) (
    empty))))))))))
theorem t787 : Blocks (decode 8 55441000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t70 (by decide +kernel)) (
    each (step 1 765483210 487653210 t128 (by decide +kernel)) (
    each (step 2 765483210 487653210 t163 (by decide +kernel)) (
    each (step 3 765483120 487653120 t163 (by decide +kernel)) (
    each (step 4 768543210 687543210 t176 (by decide +kernel)) (
    each (step 5 876543210 876543210 t179 (by decide +kernel)) (
    each (step 6 876543210 876543210 t180 (by decide +kernel)) (
    each (step 7 876543210 876543210 t181 (by decide +kernel)) (
    each (step 8 867543210 867543210 t181 (by decide +kernel)) (
    empty))))))))))
theorem t788 : Blocks (decode 8 65441000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t71 (by decide +kernel)) (
    each (step 1 765483210 487653210 t129 (by decide +kernel)) (
    each (step 2 765483210 487653210 t164 (by decide +kernel)) (
    each (step 3 765483120 487653120 t164 (by decide +kernel)) (
    each (step 4 768543210 687543210 t177 (by decide +kernel)) (
    each (step 5 786543210 786543210 t180 (by decide +kernel)) (
    each (step 6 687453210 768453210 t180 (by decide +kernel)) (
    each (step 7 876543210 876543210 t182 (by decide +kernel)) (
    each (step 8 867453210 867453210 t182 (by decide +kernel)) (
    empty))))))))))
theorem t789 : Blocks (decode 8 75441000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t72 (by decide +kernel)) (
    each (step 1 765483210 487653210 t130 (by decide +kernel)) (
    each (step 2 765483210 487653210 t165 (by decide +kernel)) (
    each (step 3 765483120 487653120 t165 (by decide +kernel)) (
    each (step 4 768543210 687543210 t178 (by decide +kernel)) (
    each (step 5 786543210 786543210 t181 (by decide +kernel)) (
    each (step 6 786543210 786543210 t182 (by decide +kernel)) (
    each (step 7 876543210 876543210 t183 (by decide +kernel)) (
    each (step 8 876543210 876543210 t184 (by decide +kernel)) (
    empty))))))))))
theorem t790 : Blocks (decode 8 55541000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t73 (by decide +kernel)) (
    each (step 1 765483210 487653210 t135 (by decide +kernel)) (
    each (step 2 765483210 487653210 t170 (by decide +kernel)) (
    each (step 3 765483120 487653120 t170 (by decide +kernel)) (
    each (step 4 765843210 587643210 t179 (by decide +kernel)) (
    each (step 5 876543210 876543210 t185 (by decide +kernel)) (
    each (step 6 876543210 876543210 t186 (by decide +kernel)) (
    each (step 7 875643210 875643210 t186 (by decide +kernel)) (
    each (step 8 865743210 857643210 t186 (by decide +kernel)) (
    empty))))))))))
theorem t791 : Blocks (decode 8 65541000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t74 (by decide +kernel)) (
    each (step 1 765483210 487653210 t136 (by decide +kernel)) (
    each (step 2 765483210 487653210 t171 (by decide +kernel)) (
    each (step 3 765483120 487653120 t171 (by decide +kernel)) (
    each (step 4 765843210 587643210 t181 (by decide +kernel)) (
    each (step 5 786543210 786543210 t186 (by decide +kernel)) (
    each (step 6 876543210 876543210 t187 (by decide +kernel)) (
    each (step 7 876543210 876543210 t188 (by decide +kernel)) (
    each (step 8 876543210 876543210 t189 (by decide +kernel)) (
    empty))))))))))
theorem t792 : Blocks (decode 8 66541000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t75 (by decide +kernel)) (
    each (step 1 765483210 487653210 t137 (by decide +kernel)) (
    each (step 2 765483210 487653210 t172 (by decide +kernel)) (
    each (step 3 765483120 487653120 t172 (by decide +kernel)) (
    each (step 4 765843210 587643210 t183 (by decide +kernel)) (
    each (step 5 768543210 687543210 t187 (by decide +kernel)) (
    each (step 6 876543210 876543210 t190 (by decide +kernel)) (
    each (step 7 876543210 876543210 t191 (by decide +kernel)) (
    each (step 8 867543210 867543210 t191 (by decide +kernel)) (
    empty))))))))))
theorem t793 : Blocks (decode 8 76541000) :=
  grow _ (by decide) (
    each (step 0 765438210 387654210 t76 (by decide +kernel)) (
    each (step 1 765483210 487653210 t138 (by decide +kernel)) (
    each (step 2 765483210 487653210 t173 (by decide +kernel)) (
    each (step 3 765483120 487653120 t173 (by decide +kernel)) (
    each (step 4 765843210 587643210 t184 (by decide +kernel)) (
    each (step 5 768543210 687543210 t189 (by decide +kernel)) (
    each (step 6 786543210 786543210 t191 (by decide +kernel)) (
    each (step 7 876543210 876543210 t192 (by decide +kernel)) (
    each (step 8 876543210 876543210 t193 (by decide +kernel)) (
    empty))))))))))
theorem t794 : Blocks (decode 8 11111100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t77 (by decide +kernel)) (
    each (step 1 876543210 876543210 t194 (by decide +kernel)) (
    each (step 2 876543210 876543210 t195 (by decide +kernel)) (
    each (step 3 876543210 876543210 t196 (by decide +kernel)) (
    each (step 4 876542310 876542310 t196 (by decide +kernel)) (
    each (step 5 876532410 876524310 t196 (by decide +kernel)) (
    each (step 6 876432510 876254310 t196 (by decide +kernel)) (
    each (step 7 875432610 872654310 t196 (by decide +kernel)) (
    each (step 8 865432710 827654310 t196 (by decide +kernel)) (
    empty))))))))))
theorem t795 : Blocks (decode 8 21111100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t78 (by decide +kernel)) (
    each (step 1 786543210 786543210 t195 (by decide +kernel)) (
    each (step 2 876543210 876543210 t197 (by decide +kernel)) (
    each (step 3 876543210 876543210 t198 (by decide +kernel)) (
    each (step 4 876542310 876542310 t198 (by decide +kernel)) (
    each (step 5 876532410 876524310 t198 (by decide +kernel)) (
    each (step 6 876432510 876254310 t198 (by decide +kernel)) (
    each (step 7 875432610 872654310 t198 (by decide +kernel)) (
    each (step 8 876543210 876543210 t199 (by decide +kernel)) (
    empty))))))))))
theorem t796 : Blocks (decode 8 31111100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t79 (by decide +kernel)) (
    each (step 1 786543210 786543210 t196 (by decide +kernel)) (
    each (step 2 786543210 786543210 t198 (by decide +kernel)) (
    each (step 3 876543210 876543210 t200 (by decide +kernel)) (
    each (step 4 876543210 876543210 t201 (by decide +kernel)) (
    each (step 5 876534210 876534210 t201 (by decide +kernel)) (
    each (step 6 876435210 876354210 t201 (by decide +kernel)) (
    each (step 7 875436210 873654210 t201 (by decide +kernel)) (
    each (step 8 876543210 876543210 t202 (by decide +kernel)) (
    empty))))))))))
theorem t797 : Blocks (decode 8 22111100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t80 (by decide +kernel)) (
    each (step 1 768543210 687543210 t197 (by decide +kernel)) (
    each (step 2 876543210 876543210 t203 (by decide +kernel)) (
    each (step 3 876543210 876543210 t204 (by decide +kernel)) (
    each (step 4 876542310 876542310 t204 (by decide +kernel)) (
    each (step 5 876532410 876524310 t204 (by decide +kernel)) (
    each (step 6 876432510 876254310 t204 (by decide +kernel)) (
    each (step 7 876543210 876543210 t205 (by decide +kernel)) (
    each (step 8 867543210 867543210 t205 (by decide +kernel)) (
    empty))))))))))
theorem t798 : Blocks (decode 8 32111100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t82 (by decide +kernel)) (
    each (step 1 768543210 687543210 t198 (by decide +kernel)) (
    each (step 2 786543210 786543210 t204 (by decide +kernel)) (
    each (step 3 876543210 876543210 t206 (by decide +kernel)) (
    each (step 4 876543210 876543210 t207 (by decide +kernel)) (
    each (step 5 876534210 876534210 t207 (by decide +kernel)) (
    each (step 6 876435210 876354210 t207 (by decide +kernel)) (
    each (step 7 876543210 876543210 t208 (by decide +kernel)) (
    each (step 8 876543210 876543210 t209 (by decide +kernel)) (
    empty))))))))))
theorem t799 : Blocks (decode 8 72111100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t83 (by decide +kernel)) (
    each (step 1 768543210 687543210 t199 (by decide +kernel)) (
    each (step 2 786543210 786543210 t205 (by decide +kernel)) (
    each (step 3 786543210 786543210 t208 (by decide +kernel)) (
    each (step 4 786542310 786542310 t208 (by decide +kernel)) (
    each (step 5 786532410 786524310 t208 (by decide +kernel)) (
    each (step 6 786432510 786254310 t208 (by decide +kernel)) (
    each (step 7 876543210 876543210 t210 (by decide +kernel)) (
    each (step 8 876543210 876543210 t211 (by decide +kernel)) (
    empty))))))))))
theorem t800 : Blocks (decode 8 33111100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t84 (by decide +kernel)) (
    each (step 1 768543210 687543210 t200 (by decide +kernel)) (
    each (step 2 768543210 687543210 t206 (by decide +kernel)) (
    each (step 3 876543210 876543210 t212 (by decide +kernel)) (
    each (step 4 876543210 876543210 t213 (by decide +kernel)) (
    each (step 5 876534210 876534210 t213 (by decide +kernel)) (
    each (step 6 876435210 876354210 t213 (by decide +kernel)) (
    each (step 7 876543210 876543210 t214 (by decide +kernel)) (
    each (step 8 867543210 867543210 t214 (by decide +kernel)) (
    empty))))))))))
theorem t801 : Blocks (decode 8 43111100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t85 (by decide +kernel)) (
    each (step 1 768543210 687543210 t201 (by decide +kernel)) (
    each (step 2 768543210 687543210 t207 (by decide +kernel)) (
    each (step 3 786543210 786543210 t213 (by decide +kernel)) (
    each (step 4 687542310 768542310 t213 (by decide +kernel)) (
    each (step 5 876543210 876543210 t215 (by decide +kernel)) (
    each (step 6 876453210 876453210 t215 (by decide +kernel)) (
    each (step 7 876543210 876543210 t216 (by decide +kernel)) (
    each (step 8 867542310 867542310 t216 (by decide +kernel)) (
    empty))))))))))
theorem t802 : Blocks (decode 8 73111100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t86 (by decide +kernel)) (
    each (step 1 768543210 687543210 t202 (by decide +kernel)) (
    each (step 2 768543210 687543210 t209 (by decide +kernel)) (
    each (step 3 786543210 786543210 t214 (by decide +kernel)) (
    each (step 4 786543210 786543210 t216 (by decide +kernel)) (
    each (step 5 786534210 786534210 t216 (by decide +kernel)) (
    each (step 6 786435210 786354210 t216 (by decide +kernel)) (
    each (step 7 876543210 876543210 t217 (by decide +kernel)) (
    each (step 8 876543210 876543210 t218 (by decide +kernel)) (
    empty))))))))))
theorem t803 : Blocks (decode 8 22211100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t87 (by decide +kernel)) (
    each (step 1 765843210 587643210 t203 (by decide +kernel)) (
    each (step 2 432876501 543287601 t203 (by decide +kernel)) (
    each (step 3 876543210 876543210 t219 (by decide +kernel)) (
    each (step 4 876542310 876542310 t219 (by decide +kernel)) (
    each (step 5 876532410 876524310 t219 (by decide +kernel)) (
    each (step 6 843276501 843276501 t219 (by decide +kernel)) (
    each (step 7 843275601 842376501 t219 (by decide +kernel)) (
    each (step 8 843265701 824376501 t219 (by decide +kernel)) (
    empty))))))))))
theorem t804 : Blocks (decode 8 32211100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t89 (by decide +kernel)) (
    each (step 1 765843210 587643210 t204 (by decide +kernel)) (
    each (step 2 786543210 786543210 t219 (by decide +kernel)) (
    each (step 3 876543210 876543210 t220 (by decide +kernel)) (
    each (step 4 876543210 876543210 t221 (by decide +kernel)) (
    each (step 5 876534210 876534210 t221 (by decide +kernel)) (
    each (step 6 876543210 876543210 t222 (by decide +kernel)) (
    each (step 7 875643210 875643210 t222 (by decide +kernel)) (
    each (step 8 876543210 876543210 t223 (by decide +kernel)) (
    empty))))))))))
theorem t805 : Blocks (decode 8 33211100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t92 (by decide +kernel)) (
    each (step 1 765843210 587643210 t206 (by decide +kernel)) (
    each (step 2 768543210 687543210 t220 (by decide +kernel)) (
    each (step 3 876543210 876543210 t224 (by decide +kernel)) (
    each (step 4 876543210 876543210 t225 (by decide +kernel)) (
    each (step 5 876534210 876534210 t225 (by decide +kernel)) (
    each (step 6 876543210 876543210 t226 (by decide +kernel)) (
    each (step 7 876543210 876543210 t227 (by decide +kernel)) (
    each (step 8 867543210 867543210 t227 (by decide +kernel)) (
    empty))))))))))
theorem t806 : Blocks (decode 8 43211100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t93 (by decide +kernel)) (
    each (step 1 765843210 587643210 t207 (by decide +kernel)) (
    each (step 2 768543210 687543210 t221 (by decide +kernel)) (
    each (step 3 786543210 786543210 t225 (by decide +kernel)) (
    each (step 4 687542310 768542310 t225 (by decide +kernel)) (
    each (step 5 876543210 876543210 t228 (by decide +kernel)) (
    each (step 6 876543210 876543210 t229 (by decide +kernel)) (
    each (step 7 876543210 876543210 t230 (by decide +kernel)) (
    each (step 8 867542310 867542310 t230 (by decide +kernel)) (
    empty))))))))))
theorem t807 : Blocks (decode 8 63211100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t94 (by decide +kernel)) (
    each (step 1 765843210 587643210 t208 (by decide +kernel)) (
    each (step 2 768543210 687543210 t222 (by decide +kernel)) (
    each (step 3 786543210 786543210 t226 (by decide +kernel)) (
    each (step 4 786543210 786543210 t229 (by decide +kernel)) (
    each (step 5 786534210 786534210 t229 (by decide +kernel)) (
    each (step 6 876543210 876543210 t231 (by decide +kernel)) (
    each (step 7 876543210 876543210 t232 (by decide +kernel)) (
    each (step 8 876543210 876543210 t233 (by decide +kernel)) (
    empty))))))))))
theorem t808 : Blocks (decode 8 73211100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t95 (by decide +kernel)) (
    each (step 1 765843210 587643210 t209 (by decide +kernel)) (
    each (step 2 768543210 687543210 t223 (by decide +kernel)) (
    each (step 3 786543210 786543210 t227 (by decide +kernel)) (
    each (step 4 786543210 786543210 t230 (by decide +kernel)) (
    each (step 5 786534210 786534210 t230 (by decide +kernel)) (
    each (step 6 786543210 786543210 t232 (by decide +kernel)) (
    each (step 7 876543210 876543210 t234 (by decide +kernel)) (
    each (step 8 876543210 876543210 t235 (by decide +kernel)) (
    empty))))))))))
theorem t809 : Blocks (decode 8 33311100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t96 (by decide +kernel)) (
    each (step 1 765843210 587643210 t212 (by decide +kernel)) (
    each (step 2 765843210 587643210 t224 (by decide +kernel)) (
    each (step 3 876543210 876543210 t236 (by decide +kernel)) (
    each (step 4 876543210 876543210 t237 (by decide +kernel)) (
    each (step 5 876534210 876534210 t237 (by decide +kernel)) (
    each (step 6 876543210 876543210 t238 (by decide +kernel)) (
    each (step 7 875643210 875643210 t238 (by decide +kernel)) (
    each (step 8 865743210 857643210 t238 (by decide +kernel)) (
    empty))))))))))
theorem t810 : Blocks (decode 8 43311100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t97 (by decide +kernel)) (
    each (step 1 765843210 587643210 t213 (by decide +kernel)) (
    each (step 2 765843210 587643210 t225 (by decide +kernel)) (
    each (step 3 786543210 786543210 t237 (by decide +kernel)) (
    each (step 4 876543210 876543210 t239 (by decide +kernel)) (
    each (step 5 876543210 876543210 t240 (by decide +kernel)) (
    each (step 6 876543210 876543210 t241 (by decide +kernel)) (
    each (step 7 875643210 875643210 t241 (by decide +kernel)) (
    each (step 8 865742310 857642310 t245 (by decide +kernel)) (
    empty))))))))))
theorem t811 : Blocks (decode 8 63311100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t98 (by decide +kernel)) (
    each (step 1 765843210 587643210 t214 (by decide +kernel)) (
    each (step 2 765843210 587643210 t227 (by decide +kernel)) (
    each (step 3 786543210 786543210 t238 (by decide +kernel)) (
    each (step 4 786543210 786543210 t241 (by decide +kernel)) (
    each (step 5 786534210 786534210 t241 (by decide +kernel)) (
    each (step 6 876543210 876543210 t242 (by decide +kernel)) (
    each (step 7 876543210 876543210 t243 (by decide +kernel)) (
    each (step 8 876543210 876543210 t244 (by decide +kernel)) (
    empty))))))))))
theorem t812 : Blocks (decode 8 54311100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t99 (by decide +kernel)) (
    each (step 1 765843210 587643210 t215 (by decide +kernel)) (
    each (step 2 765843210 587643210 t228 (by decide +kernel)) (
    each (step 3 768543210 687543210 t240 (by decide +kernel)) (
    each (step 4 758642310 685742310 t240 (by decide +kernel)) (
    each (step 5 658732410 658724310 t240 (by decide +kernel)) (
    each (step 6 876543210 876543210 t246 (by decide +kernel)) (
    each (step 7 875642310 875642310 t246 (by decide +kernel)) (
    each (step 8 865732410 857624310 t246 (by decide +kernel)) (
    empty))))))))))
theorem t813 : Blocks (decode 8 64311100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t100 (by decide +kernel)) (
    each (step 1 765843210 587643210 t216 (by decide +kernel)) (
    each (step 2 765843210 587643210 t230 (by decide +kernel)) (
    each (step 3 768543210 687543210 t241 (by decide +kernel)) (
    each (step 4 786543210 786543210 t245 (by decide +kernel)) (
    each (step 5 786543210 786543210 t246 (by decide +kernel)) (
    each (step 6 876543210 876543210 t247 (by decide +kernel)) (
    each (step 7 876543210 876543210 t248 (by decide +kernel)) (
    each (step 8 876543210 876543210 t249 (by decide +kernel)) (
    empty))))))))))
theorem t814 : Blocks (decode 8 66311100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t101 (by decide +kernel)) (
    each (step 1 765843210 587643210 t217 (by decide +kernel)) (
    each (step 2 765843210 587643210 t234 (by decide +kernel)) (
    each (step 3 768543210 687543210 t242 (by decide +kernel)) (
    each (step 4 768543210 687543210 t247 (by decide +kernel)) (
    each (step 5 768534210 687534210 t247 (by decide +kernel)) (
    each (step 6 876543210 876543210 t250 (by decide +kernel)) (
    each (step 7 876543210 876543210 t251 (by decide +kernel)) (
    each (step 8 867543210 867543210 t251 (by decide +kernel)) (
    empty))))))))))
theorem t815 : Blocks (decode 8 76311100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t102 (by decide +kernel)) (
    each (step 1 765843210 587643210 t218 (by decide +kernel)) (
    each (step 2 765843210 587643210 t235 (by decide +kernel)) (
    each (step 3 768543210 687543210 t244 (by decide +kernel)) (
    each (step 4 768543210 687543210 t249 (by decide +kernel)) (
    each (step 5 768534210 687534210 t249 (by decide +kernel)) (
    each (step 6 786543210 786543210 t251 (by decide +kernel)) (
    each (step 7 876543210 876543210 t252 (by decide +kernel)) (
    each (step 8 876543210 876543210 t253 (by decide +kernel)) (
    empty))))))))))
theorem t816 : Blocks (decode 8 32221100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t103 (by decide +kernel)) (
    each (step 1 765483210 487653210 t219 (by decide +kernel)) (
    each (step 2 732865401 584327601 t205 (by decide +kernel)) (
    each (step 3 876543210 876543210 t254 (by decide +kernel)) (
    each (step 4 876543210 876543210 t255 (by decide +kernel)) (
    each (step 5 783265401 784326501 t222 (by decide +kernel)) (
    each (step 6 783264501 784236501 t222 (by decide +kernel)) (
    each (step 7 783254601 782436501 t222 (by decide +kernel)) (
    each (step 8 876543210 876543210 t256 (by decide +kernel)) (
    empty))))))))))
theorem t817 : Blocks (decode 8 33221100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t106 (by decide +kernel)) (
    each (step 1 765483210 487653210 t220 (by decide +kernel)) (
    each (step 2 768543210 687543210 t254 (by decide +kernel)) (
    each (step 3 876543210 876543210 t257 (by decide +kernel)) (
    each (step 4 876543210 876543210 t258 (by decide +kernel)) (
    each (step 5 876543210 876543210 t259 (by decide +kernel)) (
    each (step 6 876453210 876453210 t259 (by decide +kernel)) (
    each (step 7 876543210 876543210 t260 (by decide +kernel)) (
    each (step 8 867543210 867543210 t260 (by decide +kernel)) (
    empty))))))))))
theorem t818 : Blocks (decode 8 43221100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t107 (by decide +kernel)) (
    each (step 1 765483210 487653210 t221 (by decide +kernel)) (
    each (step 2 768543210 687543210 t255 (by decide +kernel)) (
    each (step 3 786543210 786543210 t258 (by decide +kernel)) (
    each (step 4 687542310 768542310 t258 (by decide +kernel)) (
    each (step 5 876543210 876543210 t261 (by decide +kernel)) (
    each (step 6 876453210 876453210 t261 (by decide +kernel)) (
    each (step 7 876543210 876543210 t262 (by decide +kernel)) (
    each (step 8 867542310 867542310 t262 (by decide +kernel)) (
    empty))))))))))
theorem t819 : Blocks (decode 8 53221100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t108 (by decide +kernel)) (
    each (step 1 765483210 487653210 t222 (by decide +kernel)) (
    each (step 2 673285401 478326501 t222 (by decide +kernel)) (
    each (step 3 786543210 786543210 t259 (by decide +kernel)) (
    each (step 4 786543210 786543210 t261 (by decide +kernel)) (
    each (step 5 687325401 768325401 t259 (by decide +kernel)) (
    each (step 6 687325401 768325401 t261 (by decide +kernel)) (
    each (step 7 876543210 876543210 t263 (by decide +kernel)) (
    each (step 8 867325401 867325401 t263 (by decide +kernel)) (
    empty))))))))))
theorem t820 : Blocks (decode 8 73221100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t109 (by decide +kernel)) (
    each (step 1 765483210 487653210 t223 (by decide +kernel)) (
    each (step 2 768543210 687543210 t256 (by decide +kernel)) (
    each (step 3 786543210 786543210 t260 (by decide +kernel)) (
    each (step 4 786543210 786543210 t262 (by decide +kernel)) (
    each (step 5 786543210 786543210 t263 (by decide +kernel)) (
    each (step 6 786453210 786453210 t263 (by decide +kernel)) (
    each (step 7 876543210 876543210 t264 (by decide +kernel)) (
    each (step 8 876543210 876543210 t265 (by decide +kernel)) (
    empty))))))))))
theorem t821 : Blocks (decode 8 33321100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t114 (by decide +kernel)) (
    each (step 1 765483210 487653210 t224 (by decide +kernel)) (
    each (step 2 765843210 587643210 t257 (by decide +kernel)) (
    each (step 3 876543210 876543210 t266 (by decide +kernel)) (
    each (step 4 876543210 876543210 t267 (by decide +kernel)) (
    each (step 5 876543210 876543210 t268 (by decide +kernel)) (
    each (step 6 876543210 876543210 t269 (by decide +kernel)) (
    each (step 7 875643210 875643210 t269 (by decide +kernel)) (
    each (step 8 865743210 857643210 t269 (by decide +kernel)) (
    empty))))))))))
theorem t822 : Blocks (decode 8 43321100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t115 (by decide +kernel)) (
    each (step 1 765483210 487653210 t225 (by decide +kernel)) (
    each (step 2 765843210 587643210 t258 (by decide +kernel)) (
    each (step 3 786543210 786543210 t267 (by decide +kernel)) (
    each (step 4 876543210 876543210 t270 (by decide +kernel)) (
    each (step 5 876543210 876543210 t271 (by decide +kernel)) (
    each (step 6 876543210 876543210 t272 (by decide +kernel)) (
    each (step 7 875643210 875643210 t272 (by decide +kernel)) (
    each (step 8 865742310 857642310 t279 (by decide +kernel)) (
    empty))))))))))
theorem t823 : Blocks (decode 8 53321100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t116 (by decide +kernel)) (
    each (step 1 765483210 487653210 t226 (by decide +kernel)) (
    each (step 2 765843210 587643210 t259 (by decide +kernel)) (
    each (step 3 786543210 786543210 t268 (by decide +kernel)) (
    each (step 4 786543210 786543210 t271 (by decide +kernel)) (
    each (step 5 876543210 876543210 t273 (by decide +kernel)) (
    each (step 6 876543210 876543210 t274 (by decide +kernel)) (
    each (step 7 875643210 875643210 t274 (by decide +kernel)) (
    each (step 8 876543210 876543210 t275 (by decide +kernel)) (
    empty))))))))))
theorem t824 : Blocks (decode 8 63321100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t117 (by decide +kernel)) (
    each (step 1 765483210 487653210 t227 (by decide +kernel)) (
    each (step 2 765843210 587643210 t260 (by decide +kernel)) (
    each (step 3 786543210 786543210 t269 (by decide +kernel)) (
    each (step 4 786543210 786543210 t272 (by decide +kernel)) (
    each (step 5 786543210 786543210 t274 (by decide +kernel)) (
    each (step 6 876543210 876543210 t276 (by decide +kernel)) (
    each (step 7 876543210 876543210 t277 (by decide +kernel)) (
    each (step 8 876543210 876543210 t278 (by decide +kernel)) (
    empty))))))))))
theorem t825 : Blocks (decode 8 54321100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t118 (by decide +kernel)) (
    each (step 1 765483210 487653210 t229 (by decide +kernel)) (
    each (step 2 765843210 587643210 t261 (by decide +kernel)) (
    each (step 3 768543210 687543210 t271 (by decide +kernel)) (
    each (step 4 758642310 685742310 t271 (by decide +kernel)) (
    each (step 5 876543210 876543210 t280 (by decide +kernel)) (
    each (step 6 876543210 876543210 t281 (by decide +kernel)) (
    each (step 7 875642310 875642310 t281 (by decide +kernel)) (
    each (step 8 876543210 876543210 t282 (by decide +kernel)) (
    empty))))))))))
theorem t826 : Blocks (decode 8 64321100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t119 (by decide +kernel)) (
    each (step 1 765483210 487653210 t230 (by decide +kernel)) (
    each (step 2 765843210 587643210 t262 (by decide +kernel)) (
    each (step 3 768543210 687543210 t272 (by decide +kernel)) (
    each (step 4 786543210 786543210 t279 (by decide +kernel)) (
    each (step 5 786543210 786543210 t281 (by decide +kernel)) (
    each (step 6 876543210 876543210 t283 (by decide +kernel)) (
    each (step 7 876543210 876543210 t284 (by decide +kernel)) (
    each (step 8 876543210 876543210 t285 (by decide +kernel)) (
    empty))))))))))
theorem t827 : Blocks (decode 8 65321100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t120 (by decide +kernel)) (
    each (step 1 765483210 487653210 t232 (by decide +kernel)) (
    each (step 2 765843210 587643210 t263 (by decide +kernel)) (
    each (step 3 768543210 687543210 t274 (by decide +kernel)) (
    each (step 4 768543210 687543210 t281 (by decide +kernel)) (
    each (step 5 786543210 786543210 t286 (by decide +kernel)) (
    each (step 6 876543210 876543210 t287 (by decide +kernel)) (
    each (step 7 876543210 876543210 t288 (by decide +kernel)) (
    each (step 8 876543210 876543210 t289 (by decide +kernel)) (
    empty))))))))))
theorem t828 : Blocks (decode 8 66321100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t121 (by decide +kernel)) (
    each (step 1 765483210 487653210 t234 (by decide +kernel)) (
    each (step 2 765843210 587643210 t264 (by decide +kernel)) (
    each (step 3 768543210 687543210 t276 (by decide +kernel)) (
    each (step 4 768543210 687543210 t283 (by decide +kernel)) (
    each (step 5 768543210 687543210 t287 (by decide +kernel)) (
    each (step 6 876543210 876543210 t290 (by decide +kernel)) (
    each (step 7 876543210 876543210 t291 (by decide +kernel)) (
    each (step 8 867543210 867543210 t291 (by decide +kernel)) (
    empty))))))))))
theorem t829 : Blocks (decode 8 76321100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t122 (by decide +kernel)) (
    each (step 1 765483210 487653210 t235 (by decide +kernel)) (
    each (step 2 765843210 587643210 t265 (by decide +kernel)) (
    each (step 3 768543210 687543210 t278 (by decide +kernel)) (
    each (step 4 768543210 687543210 t285 (by decide +kernel)) (
    each (step 5 768543210 687543210 t289 (by decide +kernel)) (
    each (step 6 786543210 786543210 t291 (by decide +kernel)) (
    each (step 7 876543210 876543210 t292 (by decide +kernel)) (
    each (step 8 876543210 876543210 t293 (by decide +kernel)) (
    empty))))))))))
theorem t830 : Blocks (decode 8 33331100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t123 (by decide +kernel)) (
    each (step 1 765483210 487653210 t236 (by decide +kernel)) (
    each (step 2 765483210 487653210 t266 (by decide +kernel)) (
    each (step 3 876543210 876543210 t294 (by decide +kernel)) (
    each (step 4 876543210 876543210 t295 (by decide +kernel)) (
    each (step 5 876543210 876543210 t296 (by decide +kernel)) (
    each (step 6 876453210 876453210 t296 (by decide +kernel)) (
    each (step 7 875463210 874653210 t296 (by decide +kernel)) (
    each (step 8 865473210 847653210 t296 (by decide +kernel)) (
    empty))))))))))
theorem t831 : Blocks (decode 8 43331100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t124 (by decide +kernel)) (
    each (step 1 765483210 487653210 t237 (by decide +kernel)) (
    each (step 2 765483210 487653210 t267 (by decide +kernel)) (
    each (step 3 786543210 786543210 t295 (by decide +kernel)) (
    each (step 4 876543210 876543210 t297 (by decide +kernel)) (
    each (step 5 876543210 876543210 t298 (by decide +kernel)) (
    each (step 6 876453210 876453210 t298 (by decide +kernel)) (
    each (step 7 875463210 874653210 t298 (by decide +kernel)) (
    each (step 8 876543210 876543210 t299 (by decide +kernel)) (
    empty))))))))))
theorem t832 : Blocks (decode 8 53331100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t125 (by decide +kernel)) (
    each (step 1 765483210 487653210 t238 (by decide +kernel)) (
    each (step 2 765483210 487653210 t269 (by decide +kernel)) (
    each (step 3 786543210 786543210 t296 (by decide +kernel)) (
    each (step 4 786543210 786543210 t298 (by decide +kernel)) (
    each (step 5 876543210 876543210 t300 (by decide +kernel)) (
    each (step 6 876543210 876543210 t301 (by decide +kernel)) (
    each (step 7 875643210 875643210 t301 (by decide +kernel)) (
    each (step 8 876543210 876543210 t302 (by decide +kernel)) (
    empty))))))))))
theorem t833 : Blocks (decode 8 44331100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t126 (by decide +kernel)) (
    each (step 1 765483210 487653210 t239 (by decide +kernel)) (
    each (step 2 765483210 487653210 t270 (by decide +kernel)) (
    each (step 3 768543210 687543210 t297 (by decide +kernel)) (
    each (step 4 548762310 654872310 t297 (by decide +kernel)) (
    each (step 5 876543210 876543210 t303 (by decide +kernel)) (
    each (step 6 876453210 876453210 t303 (by decide +kernel)) (
    each (step 7 854762310 854762310 t303 (by decide +kernel)) (
    each (step 8 854672310 845762310 t303 (by decide +kernel)) (
    empty))))))))))
theorem t834 : Blocks (decode 8 54331100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t127 (by decide +kernel)) (
    each (step 1 765483210 487653210 t241 (by decide +kernel)) (
    each (step 2 765483210 487653210 t272 (by decide +kernel)) (
    each (step 3 768543210 687543210 t298 (by decide +kernel)) (
    each (step 4 786543210 786543210 t303 (by decide +kernel)) (
    each (step 5 876543210 876543210 t304 (by decide +kernel)) (
    each (step 6 876543210 876543210 t305 (by decide +kernel)) (
    each (step 7 876543210 876543210 t306 (by decide +kernel)) (
    each (step 8 876543210 876543210 t307 (by decide +kernel)) (
    empty))))))))))
theorem t835 : Blocks (decode 8 55331100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t128 (by decide +kernel)) (
    each (step 1 765483210 487653210 t242 (by decide +kernel)) (
    each (step 2 765483210 487653210 t276 (by decide +kernel)) (
    each (step 3 768543210 687543210 t300 (by decide +kernel)) (
    each (step 4 768543210 687543210 t304 (by decide +kernel)) (
    each (step 5 876543210 876543210 t308 (by decide +kernel)) (
    each (step 6 876543210 876543210 t309 (by decide +kernel)) (
    each (step 7 876543210 876543210 t310 (by decide +kernel)) (
    each (step 8 867543210 867543210 t310 (by decide +kernel)) (
    empty))))))))))
theorem t836 : Blocks (decode 8 65331100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t129 (by decide +kernel)) (
    each (step 1 765483210 487653210 t243 (by decide +kernel)) (
    each (step 2 765483210 487653210 t277 (by decide +kernel)) (
    each (step 3 768543210 687543210 t301 (by decide +kernel)) (
    each (step 4 768543210 687543210 t305 (by decide +kernel)) (
    each (step 5 786543210 786543210 t309 (by decide +kernel)) (
    each (step 6 687453210 768453210 t309 (by decide +kernel)) (
    each (step 7 876543210 876543210 t311 (by decide +kernel)) (
    each (step 8 867453210 867453210 t311 (by decide +kernel)) (
    empty))))))))))
theorem t837 : Blocks (decode 8 75331100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t130 (by decide +kernel)) (
    each (step 1 765483210 487653210 t244 (by decide +kernel)) (
    each (step 2 765483210 487653210 t278 (by decide +kernel)) (
    each (step 3 768543210 687543210 t302 (by decide +kernel)) (
    each (step 4 768543210 687543210 t307 (by decide +kernel)) (
    each (step 5 786543210 786543210 t310 (by decide +kernel)) (
    each (step 6 786543210 786543210 t311 (by decide +kernel)) (
    each (step 7 876543210 876543210 t312 (by decide +kernel)) (
    each (step 8 876543210 876543210 t313 (by decide +kernel)) (
    empty))))))))))
theorem t838 : Blocks (decode 8 54431100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t131 (by decide +kernel)) (
    each (step 1 765483210 487653210 t245 (by decide +kernel)) (
    each (step 2 765483210 487653210 t279 (by decide +kernel)) (
    each (step 3 765843210 587643210 t303 (by decide +kernel)) (
    each (step 4 748652310 685472310 t299 (by decide +kernel)) (
    each (step 5 876543210 876543210 t314 (by decide +kernel)) (
    each (step 6 784652310 785462310 t306 (by decide +kernel)) (
    each (step 7 784562310 784562310 t306 (by decide +kernel)) (
    each (step 8 876543210 876543210 t315 (by decide +kernel)) (
    empty))))))))))
theorem t839 : Blocks (decode 8 55431100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t132 (by decide +kernel)) (
    each (step 1 765483210 487653210 t247 (by decide +kernel)) (
    each (step 2 765483210 487653210 t283 (by decide +kernel)) (
    each (step 3 765843210 587643210 t304 (by decide +kernel)) (
    each (step 4 768543210 687543210 t314 (by decide +kernel)) (
    each (step 5 876543210 876543210 t316 (by decide +kernel)) (
    each (step 6 876543210 876543210 t317 (by decide +kernel)) (
    each (step 7 876543210 876543210 t318 (by decide +kernel)) (
    each (step 8 867543210 867543210 t318 (by decide +kernel)) (
    empty))))))))))
theorem t840 : Blocks (decode 8 65431100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t133 (by decide +kernel)) (
    each (step 1 765483210 487653210 t248 (by decide +kernel)) (
    each (step 2 765483210 487653210 t284 (by decide +kernel)) (
    each (step 3 765843210 587643210 t306 (by decide +kernel)) (
    each (step 4 674852310 578462310 t306 (by decide +kernel)) (
    each (step 5 786543210 786543210 t317 (by decide +kernel)) (
    each (step 6 687452310 768452310 t317 (by decide +kernel)) (
    each (step 7 876543210 876543210 t319 (by decide +kernel)) (
    each (step 8 867452310 867452310 t319 (by decide +kernel)) (
    empty))))))))))
theorem t841 : Blocks (decode 8 75431100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t134 (by decide +kernel)) (
    each (step 1 765483210 487653210 t249 (by decide +kernel)) (
    each (step 2 765483210 487653210 t285 (by decide +kernel)) (
    each (step 3 765843210 587643210 t307 (by decide +kernel)) (
    each (step 4 768543210 687543210 t315 (by decide +kernel)) (
    each (step 5 786543210 786543210 t318 (by decide +kernel)) (
    each (step 6 786543210 786543210 t319 (by decide +kernel)) (
    each (step 7 876543210 876543210 t320 (by decide +kernel)) (
    each (step 8 876543210 876543210 t321 (by decide +kernel)) (
    empty))))))))))
theorem t842 : Blocks (decode 8 55531100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t135 (by decide +kernel)) (
    each (step 1 765483210 487653210 t250 (by decide +kernel)) (
    each (step 2 765483210 487653210 t290 (by decide +kernel)) (
    each (step 3 765843210 587643210 t308 (by decide +kernel)) (
    each (step 4 765843210 587643210 t316 (by decide +kernel)) (
    each (step 5 876543210 876543210 t322 (by decide +kernel)) (
    each (step 6 876543210 876543210 t323 (by decide +kernel)) (
    each (step 7 875643210 875643210 t323 (by decide +kernel)) (
    each (step 8 865743210 857643210 t323 (by decide +kernel)) (
    empty))))))))))
theorem t843 : Blocks (decode 8 65531100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t136 (by decide +kernel)) (
    each (step 1 765483210 487653210 t251 (by decide +kernel)) (
    each (step 2 765483210 487653210 t291 (by decide +kernel)) (
    each (step 3 765843210 587643210 t310 (by decide +kernel)) (
    each (step 4 765843210 587643210 t318 (by decide +kernel)) (
    each (step 5 786543210 786543210 t323 (by decide +kernel)) (
    each (step 6 876543210 876543210 t324 (by decide +kernel)) (
    each (step 7 876543210 876543210 t325 (by decide +kernel)) (
    each (step 8 876543210 876543210 t326 (by decide +kernel)) (
    empty))))))))))
theorem t844 : Blocks (decode 8 66531100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t137 (by decide +kernel)) (
    each (step 1 765483210 487653210 t252 (by decide +kernel)) (
    each (step 2 765483210 487653210 t292 (by decide +kernel)) (
    each (step 3 765843210 587643210 t312 (by decide +kernel)) (
    each (step 4 765843210 587643210 t320 (by decide +kernel)) (
    each (step 5 768543210 687543210 t324 (by decide +kernel)) (
    each (step 6 876543210 876543210 t327 (by decide +kernel)) (
    each (step 7 876543210 876543210 t328 (by decide +kernel)) (
    each (step 8 867543210 867543210 t328 (by decide +kernel)) (
    empty))))))))))
theorem t845 : Blocks (decode 8 76531100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t138 (by decide +kernel)) (
    each (step 1 765483210 487653210 t253 (by decide +kernel)) (
    each (step 2 765483210 487653210 t293 (by decide +kernel)) (
    each (step 3 765843210 587643210 t313 (by decide +kernel)) (
    each (step 4 765843210 587643210 t321 (by decide +kernel)) (
    each (step 5 768543210 687543210 t326 (by decide +kernel)) (
    each (step 6 786543210 786543210 t328 (by decide +kernel)) (
    each (step 7 876543210 876543210 t329 (by decide +kernel)) (
    each (step 8 876543210 876543210 t330 (by decide +kernel)) (
    empty))))))))))
theorem t846 : Blocks (decode 8 33222100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t139 (by decide +kernel)) (
    each (step 1 765438210 387654210 t254 (by decide +kernel)) (
    each (step 2 762854301 587432601 t210 (by decide +kernel)) (
    each (step 3 876543210 876543210 t331 (by decide +kernel)) (
    each (step 4 768254301 687432501 t231 (by decide +kernel)) (
    each (step 5 768253401 687423501 t231 (by decide +kernel)) (
    each (step 6 768243501 687243501 t231 (by decide +kernel)) (
    each (step 7 876543210 876543210 t332 (by decide +kernel)) (
    each (step 8 867543210 867543210 t332 (by decide +kernel)) (
    empty))))))))))
theorem t847 : Blocks (decode 8 73222100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t140 (by decide +kernel)) (
    each (step 1 765438210 387654210 t256 (by decide +kernel)) (
    each (step 2 762854301 587432601 t211 (by decide +kernel)) (
    each (step 3 786543210 786543210 t332 (by decide +kernel)) (
    each (step 4 768254301 687432501 t233 (by decide +kernel)) (
    each (step 5 768253401 687423501 t233 (by decide +kernel)) (
    each (step 6 768243501 687243501 t233 (by decide +kernel)) (
    each (step 7 876543210 876543210 t333 (by decide +kernel)) (
    each (step 8 876543210 876543210 t334 (by decide +kernel)) (
    empty))))))))))
theorem t848 : Blocks (decode 8 33322100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t144 (by decide +kernel)) (
    each (step 1 765438210 387654210 t257 (by decide +kernel)) (
    each (step 2 765843210 587643210 t331 (by decide +kernel)) (
    each (step 3 876543210 876543210 t335 (by decide +kernel)) (
    each (step 4 876543210 876543210 t336 (by decide +kernel)) (
    each (step 5 876534210 876534210 t336 (by decide +kernel)) (
    each (step 6 876543210 876543210 t337 (by decide +kernel)) (
    each (step 7 875643210 875643210 t337 (by decide +kernel)) (
    each (step 8 865743210 857643210 t337 (by decide +kernel)) (
    empty))))))))))
theorem t849 : Blocks (decode 8 43322100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t145 (by decide +kernel)) (
    each (step 1 765438210 387654210 t259 (by decide +kernel)) (
    each (step 2 657284301 468732501 t231 (by decide +kernel)) (
    each (step 3 786543210 786543210 t336 (by decide +kernel)) (
    each (step 4 658724301 658732401 t273 (by decide +kernel)) (
    each (step 5 658724301 658732401 t280 (by decide +kernel)) (
    each (step 6 876543210 876543210 t338 (by decide +kernel)) (
    each (step 7 875643210 875643210 t338 (by decide +kernel)) (
    each (step 8 865724301 857632401 t286 (by decide +kernel)) (
    empty))))))))))
theorem t850 : Blocks (decode 8 63322100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t146 (by decide +kernel)) (
    each (step 1 765438210 387654210 t260 (by decide +kernel)) (
    each (step 2 765843210 587643210 t332 (by decide +kernel)) (
    each (step 3 786543210 786543210 t337 (by decide +kernel)) (
    each (step 4 786543210 786543210 t338 (by decide +kernel)) (
    each (step 5 786534210 786534210 t338 (by decide +kernel)) (
    each (step 6 876543210 876543210 t339 (by decide +kernel)) (
    each (step 7 876543210 876543210 t340 (by decide +kernel)) (
    each (step 8 876543210 876543210 t341 (by decide +kernel)) (
    empty))))))))))
theorem t851 : Blocks (decode 8 64322100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t147 (by decide +kernel)) (
    each (step 1 765438210 387654210 t263 (by decide +kernel)) (
    each (step 2 756284301 486732501 t233 (by decide +kernel)) (
    each (step 3 768543210 687543210 t338 (by decide +kernel)) (
    each (step 4 758624301 685732401 t275 (by decide +kernel)) (
    each (step 5 758624301 685732401 t282 (by decide +kernel)) (
    each (step 6 876543210 876543210 t342 (by decide +kernel)) (
    each (step 7 785624301 785632401 t288 (by decide +kernel)) (
    each (step 8 876543210 876543210 t343 (by decide +kernel)) (
    empty))))))))))
theorem t852 : Blocks (decode 8 66322100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t148 (by decide +kernel)) (
    each (step 1 765438210 387654210 t264 (by decide +kernel)) (
    each (step 2 765843210 587643210 t333 (by decide +kernel)) (
    each (step 3 768543210 687543210 t339 (by decide +kernel)) (
    each (step 4 768543210 687543210 t342 (by decide +kernel)) (
    each (step 5 768534210 687534210 t342 (by decide +kernel)) (
    each (step 6 876543210 876543210 t344 (by decide +kernel)) (
    each (step 7 876543210 876543210 t345 (by decide +kernel)) (
    each (step 8 867543210 867543210 t345 (by decide +kernel)) (
    empty))))))))))
theorem t853 : Blocks (decode 8 76322100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t149 (by decide +kernel)) (
    each (step 1 765438210 387654210 t265 (by decide +kernel)) (
    each (step 2 765843210 587643210 t334 (by decide +kernel)) (
    each (step 3 768543210 687543210 t341 (by decide +kernel)) (
    each (step 4 768543210 687543210 t343 (by decide +kernel)) (
    each (step 5 768534210 687534210 t343 (by decide +kernel)) (
    each (step 6 786543210 786543210 t345 (by decide +kernel)) (
    each (step 7 876543210 876543210 t346 (by decide +kernel)) (
    each (step 8 876543210 876543210 t347 (by decide +kernel)) (
    empty))))))))))
theorem t854 : Blocks (decode 8 33332100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t158 (by decide +kernel)) (
    each (step 1 765438210 387654210 t266 (by decide +kernel)) (
    each (step 2 765483210 487653210 t335 (by decide +kernel)) (
    each (step 3 876543210 876543210 t348 (by decide +kernel)) (
    each (step 4 876543210 876543210 t349 (by decide +kernel)) (
    each (step 5 876543210 876543210 t350 (by decide +kernel)) (
    each (step 6 876453210 876453210 t350 (by decide +kernel)) (
    each (step 7 875463210 874653210 t350 (by decide +kernel)) (
    each (step 8 865473210 847653210 t350 (by decide +kernel)) (
    empty))))))))))
theorem t855 : Blocks (decode 8 43332100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t159 (by decide +kernel)) (
    each (step 1 765438210 387654210 t268 (by decide +kernel)) (
    each (step 2 765483210 487653210 t336 (by decide +kernel)) (
    each (step 3 786543210 786543210 t349 (by decide +kernel)) (
    each (step 4 876543210 876543210 t351 (by decide +kernel)) (
    each (step 5 876543210 876543210 t352 (by decide +kernel)) (
    each (step 6 876453210 876453210 t352 (by decide +kernel)) (
    each (step 7 875463210 874653210 t352 (by decide +kernel)) (
    each (step 8 876543210 876543210 t353 (by decide +kernel)) (
    empty))))))))))
theorem t856 : Blocks (decode 8 53332100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t160 (by decide +kernel)) (
    each (step 1 765438210 387654210 t269 (by decide +kernel)) (
    each (step 2 765483210 487653210 t337 (by decide +kernel)) (
    each (step 3 786543210 786543210 t350 (by decide +kernel)) (
    each (step 4 786543210 786543210 t352 (by decide +kernel)) (
    each (step 5 876543210 876543210 t354 (by decide +kernel)) (
    each (step 6 876543210 876543210 t355 (by decide +kernel)) (
    each (step 7 875643210 875643210 t355 (by decide +kernel)) (
    each (step 8 876543210 876543210 t356 (by decide +kernel)) (
    empty))))))))))
theorem t857 : Blocks (decode 8 44332100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t161 (by decide +kernel)) (
    each (step 1 765438210 387654210 t273 (by decide +kernel)) (
    each (step 2 547628301 365872401 t273 (by decide +kernel)) (
    each (step 3 768543210 687543210 t351 (by decide +kernel)) (
    each (step 4 548762301 654872301 t351 (by decide +kernel)) (
    each (step 5 876543210 876543210 t357 (by decide +kernel)) (
    each (step 6 876453210 876453210 t357 (by decide +kernel)) (
    each (step 7 854762301 854762301 t357 (by decide +kernel)) (
    each (step 8 854672301 845762301 t357 (by decide +kernel)) (
    empty))))))))))
theorem t858 : Blocks (decode 8 54332100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t162 (by decide +kernel)) (
    each (step 1 765438210 387654210 t274 (by decide +kernel)) (
    each (step 2 765483210 487653210 t338 (by decide +kernel)) (
    each (step 3 768543210 687543210 t352 (by decide +kernel)) (
    each (step 4 786543210 786543210 t357 (by decide +kernel)) (
    each (step 5 876543210 876543210 t358 (by decide +kernel)) (
    each (step 6 876543210 876543210 t359 (by decide +kernel)) (
    each (step 7 876543210 876543210 t360 (by decide +kernel)) (
    each (step 8 876543210 876543210 t361 (by decide +kernel)) (
    empty))))))))))
theorem t859 : Blocks (decode 8 55332100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t163 (by decide +kernel)) (
    each (step 1 765438210 387654210 t276 (by decide +kernel)) (
    each (step 2 765483210 487653210 t339 (by decide +kernel)) (
    each (step 3 768543210 687543210 t354 (by decide +kernel)) (
    each (step 4 768543210 687543210 t358 (by decide +kernel)) (
    each (step 5 876543210 876543210 t362 (by decide +kernel)) (
    each (step 6 876543210 876543210 t363 (by decide +kernel)) (
    each (step 7 876543210 876543210 t364 (by decide +kernel)) (
    each (step 8 867543210 867543210 t364 (by decide +kernel)) (
    empty))))))))))
theorem t860 : Blocks (decode 8 65332100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t164 (by decide +kernel)) (
    each (step 1 765438210 387654210 t277 (by decide +kernel)) (
    each (step 2 765483210 487653210 t340 (by decide +kernel)) (
    each (step 3 768543210 687543210 t355 (by decide +kernel)) (
    each (step 4 768543210 687543210 t359 (by decide +kernel)) (
    each (step 5 786543210 786543210 t363 (by decide +kernel)) (
    each (step 6 687453210 768453210 t363 (by decide +kernel)) (
    each (step 7 876543210 876543210 t365 (by decide +kernel)) (
    each (step 8 867453210 867453210 t365 (by decide +kernel)) (
    empty))))))))))
theorem t861 : Blocks (decode 8 75332100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t165 (by decide +kernel)) (
    each (step 1 765438210 387654210 t278 (by decide +kernel)) (
    each (step 2 765483210 487653210 t341 (by decide +kernel)) (
    each (step 3 768543210 687543210 t356 (by decide +kernel)) (
    each (step 4 768543210 687543210 t361 (by decide +kernel)) (
    each (step 5 786543210 786543210 t364 (by decide +kernel)) (
    each (step 6 786543210 786543210 t365 (by decide +kernel)) (
    each (step 7 876543210 876543210 t366 (by decide +kernel)) (
    each (step 8 876543210 876543210 t367 (by decide +kernel)) (
    empty))))))))))
theorem t862 : Blocks (decode 8 54432100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t166 (by decide +kernel)) (
    each (step 1 765438210 387654210 t286 (by decide +kernel)) (
    each (step 2 746528301 386572401 t275 (by decide +kernel)) (
    each (step 3 765843210 587643210 t357 (by decide +kernel)) (
    each (step 4 748652301 685472301 t353 (by decide +kernel)) (
    each (step 5 876543210 876543210 t368 (by decide +kernel)) (
    each (step 6 784652301 785462301 t360 (by decide +kernel)) (
    each (step 7 784562301 784562301 t360 (by decide +kernel)) (
    each (step 8 876543210 876543210 t369 (by decide +kernel)) (
    empty))))))))))
theorem t863 : Blocks (decode 8 55432100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t167 (by decide +kernel)) (
    each (step 1 765438210 387654210 t287 (by decide +kernel)) (
    each (step 2 765483210 487653210 t342 (by decide +kernel)) (
    each (step 3 765843210 587643210 t358 (by decide +kernel)) (
    each (step 4 768543210 687543210 t368 (by decide +kernel)) (
    each (step 5 876543210 876543210 t370 (by decide +kernel)) (
    each (step 6 876543210 876543210 t371 (by decide +kernel)) (
    each (step 7 876543210 876543210 t372 (by decide +kernel)) (
    each (step 8 867543210 867543210 t372 (by decide +kernel)) (
    empty))))))))))
theorem t864 : Blocks (decode 8 65432100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t168 (by decide +kernel)) (
    each (step 1 765438210 387654210 t288 (by decide +kernel)) (
    each (step 2 674528301 378562401 t288 (by decide +kernel)) (
    each (step 3 765843210 587643210 t360 (by decide +kernel)) (
    each (step 4 674852301 578462301 t360 (by decide +kernel)) (
    each (step 5 786543210 786543210 t371 (by decide +kernel)) (
    each (step 6 687452301 768452301 t371 (by decide +kernel)) (
    each (step 7 876543210 876543210 t373 (by decide +kernel)) (
    each (step 8 867452301 867452301 t373 (by decide +kernel)) (
    empty))))))))))
theorem t865 : Blocks (decode 8 75432100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t169 (by decide +kernel)) (
    each (step 1 765438210 387654210 t289 (by decide +kernel)) (
    each (step 2 765483210 487653210 t343 (by decide +kernel)) (
    each (step 3 765843210 587643210 t361 (by decide +kernel)) (
    each (step 4 768543210 687543210 t369 (by decide +kernel)) (
    each (step 5 786543210 786543210 t372 (by decide +kernel)) (
    each (step 6 786543210 786543210 t373 (by decide +kernel)) (
    each (step 7 876543210 876543210 t374 (by decide +kernel)) (
    each (step 8 876543210 876543210 t375 (by decide +kernel)) (
    empty))))))))))
theorem t866 : Blocks (decode 8 55532100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t170 (by decide +kernel)) (
    each (step 1 765438210 387654210 t290 (by decide +kernel)) (
    each (step 2 765483210 487653210 t344 (by decide +kernel)) (
    each (step 3 765843210 587643210 t362 (by decide +kernel)) (
    each (step 4 765843210 587643210 t370 (by decide +kernel)) (
    each (step 5 876543210 876543210 t376 (by decide +kernel)) (
    each (step 6 876543210 876543210 t377 (by decide +kernel)) (
    each (step 7 875643210 875643210 t377 (by decide +kernel)) (
    each (step 8 865743210 857643210 t377 (by decide +kernel)) (
    empty))))))))))
theorem t867 : Blocks (decode 8 65532100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t171 (by decide +kernel)) (
    each (step 1 765438210 387654210 t291 (by decide +kernel)) (
    each (step 2 765483210 487653210 t345 (by decide +kernel)) (
    each (step 3 765843210 587643210 t364 (by decide +kernel)) (
    each (step 4 765843210 587643210 t372 (by decide +kernel)) (
    each (step 5 786543210 786543210 t377 (by decide +kernel)) (
    each (step 6 876543210 876543210 t378 (by decide +kernel)) (
    each (step 7 876543210 876543210 t379 (by decide +kernel)) (
    each (step 8 876543210 876543210 t380 (by decide +kernel)) (
    empty))))))))))
theorem t868 : Blocks (decode 8 66532100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t172 (by decide +kernel)) (
    each (step 1 765438210 387654210 t292 (by decide +kernel)) (
    each (step 2 765483210 487653210 t346 (by decide +kernel)) (
    each (step 3 765843210 587643210 t366 (by decide +kernel)) (
    each (step 4 765843210 587643210 t374 (by decide +kernel)) (
    each (step 5 768543210 687543210 t378 (by decide +kernel)) (
    each (step 6 876543210 876543210 t381 (by decide +kernel)) (
    each (step 7 876543210 876543210 t382 (by decide +kernel)) (
    each (step 8 867543210 867543210 t382 (by decide +kernel)) (
    empty))))))))))
theorem t869 : Blocks (decode 8 76532100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t173 (by decide +kernel)) (
    each (step 1 765438210 387654210 t293 (by decide +kernel)) (
    each (step 2 765483210 487653210 t347 (by decide +kernel)) (
    each (step 3 765843210 587643210 t367 (by decide +kernel)) (
    each (step 4 765843210 587643210 t375 (by decide +kernel)) (
    each (step 5 768543210 687543210 t380 (by decide +kernel)) (
    each (step 6 786543210 786543210 t382 (by decide +kernel)) (
    each (step 7 876543210 876543210 t383 (by decide +kernel)) (
    each (step 8 876543210 876543210 t384 (by decide +kernel)) (
    empty))))))))))
theorem t870 : Blocks (decode 8 33333100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t174 (by decide +kernel)) (
    each (step 1 765438210 387654210 t294 (by decide +kernel)) (
    each (step 2 765438210 387654210 t348 (by decide +kernel)) (
    each (step 3 876543210 876543210 t385 (by decide +kernel)) (
    each (step 4 876543210 876543210 t386 (by decide +kernel)) (
    each (step 5 876534210 876534210 t386 (by decide +kernel)) (
    each (step 6 876435210 876354210 t386 (by decide +kernel)) (
    each (step 7 875436210 873654210 t386 (by decide +kernel)) (
    each (step 8 865437210 837654210 t386 (by decide +kernel)) (
    empty))))))))))
theorem t871 : Blocks (decode 8 43333100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t175 (by decide +kernel)) (
    each (step 1 765438210 387654210 t296 (by decide +kernel)) (
    each (step 2 765438210 387654210 t350 (by decide +kernel)) (
    each (step 3 786543210 786543210 t386 (by decide +kernel)) (
    each (step 4 876543210 876543210 t387 (by decide +kernel)) (
    each (step 5 876543210 876543210 t388 (by decide +kernel)) (
    each (step 6 876453210 876453210 t388 (by decide +kernel)) (
    each (step 7 875463210 874653210 t388 (by decide +kernel)) (
    each (step 8 876543210 876543210 t389 (by decide +kernel)) (
    empty))))))))))
theorem t872 : Blocks (decode 8 44333100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t176 (by decide +kernel)) (
    each (step 1 765438210 387654210 t300 (by decide +kernel)) (
    each (step 2 765438210 387654210 t354 (by decide +kernel)) (
    each (step 3 768543210 687543210 t387 (by decide +kernel)) (
    each (step 4 876543210 876543210 t390 (by decide +kernel)) (
    each (step 5 876543210 876543210 t391 (by decide +kernel)) (
    each (step 6 876453210 876453210 t391 (by decide +kernel)) (
    each (step 7 876543210 876543210 t392 (by decide +kernel)) (
    each (step 8 867543210 867543210 t392 (by decide +kernel)) (
    empty))))))))))
theorem t873 : Blocks (decode 8 54333100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t177 (by decide +kernel)) (
    each (step 1 765438210 387654210 t301 (by decide +kernel)) (
    each (step 2 765438210 387654210 t355 (by decide +kernel)) (
    each (step 3 768543210 687543210 t388 (by decide +kernel)) (
    each (step 4 786543210 786543210 t391 (by decide +kernel)) (
    each (step 5 687534210 768534210 t391 (by decide +kernel)) (
    each (step 6 876543210 876543210 t393 (by decide +kernel)) (
    each (step 7 876543210 876543210 t394 (by decide +kernel)) (
    each (step 8 867534210 867534210 t394 (by decide +kernel)) (
    empty))))))))))
theorem t874 : Blocks (decode 8 74333100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t178 (by decide +kernel)) (
    each (step 1 765438210 387654210 t302 (by decide +kernel)) (
    each (step 2 765438210 387654210 t356 (by decide +kernel)) (
    each (step 3 768543210 687543210 t389 (by decide +kernel)) (
    each (step 4 786543210 786543210 t392 (by decide +kernel)) (
    each (step 5 786543210 786543210 t394 (by decide +kernel)) (
    each (step 6 786453210 786453210 t394 (by decide +kernel)) (
    each (step 7 876543210 876543210 t395 (by decide +kernel)) (
    each (step 8 876543210 876543210 t396 (by decide +kernel)) (
    empty))))))))))
theorem t875 : Blocks (decode 8 44433100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t179 (by decide +kernel)) (
    each (step 1 765438210 387654210 t308 (by decide +kernel)) (
    each (step 2 765438210 387654210 t362 (by decide +kernel)) (
    each (step 3 765843210 587643210 t390 (by decide +kernel)) (
    each (step 4 876543210 876543210 t397 (by decide +kernel)) (
    each (step 5 876543210 876543210 t398 (by decide +kernel)) (
    each (step 6 876543210 876543210 t399 (by decide +kernel)) (
    each (step 7 875643210 875643210 t399 (by decide +kernel)) (
    each (step 8 865743210 857643210 t399 (by decide +kernel)) (
    empty))))))))))
theorem t876 : Blocks (decode 8 54433100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t180 (by decide +kernel)) (
    each (step 1 765438210 387654210 t309 (by decide +kernel)) (
    each (step 2 765438210 387654210 t363 (by decide +kernel)) (
    each (step 3 765843210 587643210 t391 (by decide +kernel)) (
    each (step 4 786543210 786543210 t398 (by decide +kernel)) (
    each (step 5 876543210 876543210 t400 (by decide +kernel)) (
    each (step 6 876543210 876543210 t401 (by decide +kernel)) (
    each (step 7 875643210 875643210 t401 (by decide +kernel)) (
    each (step 8 865734210 857634210 t405 (by decide +kernel)) (
    empty))))))))))
theorem t877 : Blocks (decode 8 64433100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t181 (by decide +kernel)) (
    each (step 1 765438210 387654210 t310 (by decide +kernel)) (
    each (step 2 765438210 387654210 t364 (by decide +kernel)) (
    each (step 3 765843210 587643210 t392 (by decide +kernel)) (
    each (step 4 786543210 786543210 t399 (by decide +kernel)) (
    each (step 5 786543210 786543210 t401 (by decide +kernel)) (
    each (step 6 876543210 876543210 t402 (by decide +kernel)) (
    each (step 7 876543210 876543210 t403 (by decide +kernel)) (
    each (step 8 876543210 876543210 t404 (by decide +kernel)) (
    empty))))))))))
theorem t878 : Blocks (decode 8 65433100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t182 (by decide +kernel)) (
    each (step 1 765438210 387654210 t311 (by decide +kernel)) (
    each (step 2 765438210 387654210 t365 (by decide +kernel)) (
    each (step 3 765843210 587643210 t394 (by decide +kernel)) (
    each (step 4 768543210 687543210 t401 (by decide +kernel)) (
    each (step 5 786543210 786543210 t405 (by decide +kernel)) (
    each (step 6 876543210 876543210 t406 (by decide +kernel)) (
    each (step 7 876543210 876543210 t407 (by decide +kernel)) (
    each (step 8 876543210 876543210 t408 (by decide +kernel)) (
    empty))))))))))
theorem t879 : Blocks (decode 8 66433100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t183 (by decide +kernel)) (
    each (step 1 765438210 387654210 t312 (by decide +kernel)) (
    each (step 2 765438210 387654210 t366 (by decide +kernel)) (
    each (step 3 765843210 587643210 t395 (by decide +kernel)) (
    each (step 4 768543210 687543210 t402 (by decide +kernel)) (
    each (step 5 768543210 687543210 t406 (by decide +kernel)) (
    each (step 6 876543210 876543210 t409 (by decide +kernel)) (
    each (step 7 876543210 876543210 t410 (by decide +kernel)) (
    each (step 8 867543210 867543210 t410 (by decide +kernel)) (
    empty))))))))))
theorem t880 : Blocks (decode 8 76433100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t184 (by decide +kernel)) (
    each (step 1 765438210 387654210 t313 (by decide +kernel)) (
    each (step 2 765438210 387654210 t367 (by decide +kernel)) (
    each (step 3 765843210 587643210 t396 (by decide +kernel)) (
    each (step 4 768543210 687543210 t404 (by decide +kernel)) (
    each (step 5 768543210 687543210 t408 (by decide +kernel)) (
    each (step 6 786543210 786543210 t410 (by decide +kernel)) (
    each (step 7 876543210 876543210 t411 (by decide +kernel)) (
    each (step 8 876543210 876543210 t412 (by decide +kernel)) (
    empty))))))))))
theorem t881 : Blocks (decode 8 44443100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t185 (by decide +kernel)) (
    each (step 1 765438210 387654210 t322 (by decide +kernel)) (
    each (step 2 765438210 387654210 t376 (by decide +kernel)) (
    each (step 3 765483210 487653210 t397 (by decide +kernel)) (
    each (step 4 876543210 876543210 t413 (by decide +kernel)) (
    each (step 5 876543210 876543210 t414 (by decide +kernel)) (
    each (step 6 876453210 876453210 t414 (by decide +kernel)) (
    each (step 7 875463210 874653210 t414 (by decide +kernel)) (
    each (step 8 865473210 847653210 t414 (by decide +kernel)) (
    empty))))))))))
theorem t882 : Blocks (decode 8 54443100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t186 (by decide +kernel)) (
    each (step 1 765438210 387654210 t323 (by decide +kernel)) (
    each (step 2 765438210 387654210 t377 (by decide +kernel)) (
    each (step 3 765483210 487653210 t399 (by decide +kernel)) (
    each (step 4 786543210 786543210 t414 (by decide +kernel)) (
    each (step 5 876543210 876543210 t415 (by decide +kernel)) (
    each (step 6 876543210 876543210 t416 (by decide +kernel)) (
    each (step 7 875643210 875643210 t416 (by decide +kernel)) (
    each (step 8 876543210 876543210 t417 (by decide +kernel)) (
    empty))))))))))
theorem t883 : Blocks (decode 8 55443100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t187 (by decide +kernel)) (
    each (step 1 765438210 387654210 t324 (by decide +kernel)) (
    each (step 2 765438210 387654210 t378 (by decide +kernel)) (
    each (step 3 765483210 487653210 t402 (by decide +kernel)) (
    each (step 4 768543210 687543210 t415 (by decide +kernel)) (
    each (step 5 876543210 876543210 t418 (by decide +kernel)) (
    each (step 6 876543210 876543210 t419 (by decide +kernel)) (
    each (step 7 876543210 876543210 t420 (by decide +kernel)) (
    each (step 8 867543210 867543210 t420 (by decide +kernel)) (
    empty))))))))))
theorem t884 : Blocks (decode 8 65443100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t188 (by decide +kernel)) (
    each (step 1 765438210 387654210 t325 (by decide +kernel)) (
    each (step 2 765438210 387654210 t379 (by decide +kernel)) (
    each (step 3 765483210 487653210 t403 (by decide +kernel)) (
    each (step 4 768543210 687543210 t416 (by decide +kernel)) (
    each (step 5 786543210 786543210 t419 (by decide +kernel)) (
    each (step 6 687453210 768453210 t419 (by decide +kernel)) (
    each (step 7 876543210 876543210 t421 (by decide +kernel)) (
    each (step 8 867453210 867453210 t421 (by decide +kernel)) (
    empty))))))))))
theorem t885 : Blocks (decode 8 75443100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t189 (by decide +kernel)) (
    each (step 1 765438210 387654210 t326 (by decide +kernel)) (
    each (step 2 765438210 387654210 t380 (by decide +kernel)) (
    each (step 3 765483210 487653210 t404 (by decide +kernel)) (
    each (step 4 768543210 687543210 t417 (by decide +kernel)) (
    each (step 5 786543210 786543210 t420 (by decide +kernel)) (
    each (step 6 786543210 786543210 t421 (by decide +kernel)) (
    each (step 7 876543210 876543210 t422 (by decide +kernel)) (
    each (step 8 876543210 876543210 t423 (by decide +kernel)) (
    empty))))))))))
theorem t886 : Blocks (decode 8 55543100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t190 (by decide +kernel)) (
    each (step 1 765438210 387654210 t327 (by decide +kernel)) (
    each (step 2 765438210 387654210 t381 (by decide +kernel)) (
    each (step 3 765483210 487653210 t409 (by decide +kernel)) (
    each (step 4 765843210 587643210 t418 (by decide +kernel)) (
    each (step 5 876543210 876543210 t424 (by decide +kernel)) (
    each (step 6 876543210 876543210 t425 (by decide +kernel)) (
    each (step 7 875643210 875643210 t425 (by decide +kernel)) (
    each (step 8 865743210 857643210 t425 (by decide +kernel)) (
    empty))))))))))
theorem t887 : Blocks (decode 8 65543100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t191 (by decide +kernel)) (
    each (step 1 765438210 387654210 t328 (by decide +kernel)) (
    each (step 2 765438210 387654210 t382 (by decide +kernel)) (
    each (step 3 765483210 487653210 t410 (by decide +kernel)) (
    each (step 4 765843210 587643210 t420 (by decide +kernel)) (
    each (step 5 786543210 786543210 t425 (by decide +kernel)) (
    each (step 6 876543210 876543210 t426 (by decide +kernel)) (
    each (step 7 876543210 876543210 t427 (by decide +kernel)) (
    each (step 8 876543210 876543210 t428 (by decide +kernel)) (
    empty))))))))))
theorem t888 : Blocks (decode 8 66543100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t192 (by decide +kernel)) (
    each (step 1 765438210 387654210 t329 (by decide +kernel)) (
    each (step 2 765438210 387654210 t383 (by decide +kernel)) (
    each (step 3 765483210 487653210 t411 (by decide +kernel)) (
    each (step 4 765843210 587643210 t422 (by decide +kernel)) (
    each (step 5 768543210 687543210 t426 (by decide +kernel)) (
    each (step 6 876543210 876543210 t429 (by decide +kernel)) (
    each (step 7 876543210 876543210 t430 (by decide +kernel)) (
    each (step 8 867543210 867543210 t430 (by decide +kernel)) (
    empty))))))))))
theorem t889 : Blocks (decode 8 76543100) :=
  grow _ (by decide) (
    each (step 0 765432810 287654310 t193 (by decide +kernel)) (
    each (step 1 765438210 387654210 t330 (by decide +kernel)) (
    each (step 2 765438210 387654210 t384 (by decide +kernel)) (
    each (step 3 765483210 487653210 t412 (by decide +kernel)) (
    each (step 4 765843210 587643210 t423 (by decide +kernel)) (
    each (step 5 768543210 687543210 t428 (by decide +kernel)) (
    each (step 6 786543210 786543210 t430 (by decide +kernel)) (
    each (step 7 876543210 876543210 t431 (by decide +kernel)) (
    each (step 8 876543210 876543210 t432 (by decide +kernel)) (
    empty))))))))))
theorem t890 : Blocks (decode 8 11111110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t194 (by decide +kernel)) (
    each (step 1 876543210 876543210 t433 (by decide +kernel)) (
    each (step 2 876543210 876543210 t434 (by decide +kernel)) (
    each (step 3 876543120 876543120 t434 (by decide +kernel)) (
    each (step 4 876542130 876541320 t434 (by decide +kernel)) (
    each (step 5 876532140 876514320 t434 (by decide +kernel)) (
    each (step 6 876432150 876154320 t434 (by decide +kernel)) (
    each (step 7 875432160 871654320 t434 (by decide +kernel)) (
    each (step 8 865432170 817654320 t434 (by decide +kernel)) (
    empty))))))))))
theorem t891 : Blocks (decode 8 21111110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t196 (by decide +kernel)) (
    each (step 1 786543210 786543210 t434 (by decide +kernel)) (
    each (step 2 876543210 876543210 t435 (by decide +kernel)) (
    each (step 3 876543210 876543210 t436 (by decide +kernel)) (
    each (step 4 876542310 876542310 t436 (by decide +kernel)) (
    each (step 5 876532410 876524310 t436 (by decide +kernel)) (
    each (step 6 876432510 876254310 t436 (by decide +kernel)) (
    each (step 7 875432610 872654310 t436 (by decide +kernel)) (
    each (step 8 876543210 876543210 t437 (by decide +kernel)) (
    empty))))))))))
theorem t892 : Blocks (decode 8 22111110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t200 (by decide +kernel)) (
    each (step 1 768543210 687543210 t435 (by decide +kernel)) (
    each (step 2 876543210 876543210 t438 (by decide +kernel)) (
    each (step 3 876543210 876543210 t439 (by decide +kernel)) (
    each (step 4 876542310 876542310 t439 (by decide +kernel)) (
    each (step 5 876532410 876524310 t439 (by decide +kernel)) (
    each (step 6 876432510 876254310 t439 (by decide +kernel)) (
    each (step 7 876543210 876543210 t440 (by decide +kernel)) (
    each (step 8 867543210 867543210 t440 (by decide +kernel)) (
    empty))))))))))
theorem t893 : Blocks (decode 8 32111110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t201 (by decide +kernel)) (
    each (step 1 768543210 687543210 t436 (by decide +kernel)) (
    each (step 2 786543210 786543210 t439 (by decide +kernel)) (
    each (step 3 687543120 768543120 t439 (by decide +kernel)) (
    each (step 4 876543210 876543210 t441 (by decide +kernel)) (
    each (step 5 876534210 876534210 t441 (by decide +kernel)) (
    each (step 6 876435210 876354210 t441 (by decide +kernel)) (
    each (step 7 876543210 876543210 t442 (by decide +kernel)) (
    each (step 8 867543120 867543120 t442 (by decide +kernel)) (
    empty))))))))))
theorem t894 : Blocks (decode 8 72111110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t202 (by decide +kernel)) (
    each (step 1 768543210 687543210 t437 (by decide +kernel)) (
    each (step 2 786543210 786543210 t440 (by decide +kernel)) (
    each (step 3 786543210 786543210 t442 (by decide +kernel)) (
    each (step 4 786542310 786542310 t442 (by decide +kernel)) (
    each (step 5 786532410 786524310 t442 (by decide +kernel)) (
    each (step 6 786432510 786254310 t442 (by decide +kernel)) (
    each (step 7 876543210 876543210 t443 (by decide +kernel)) (
    each (step 8 876543210 876543210 t444 (by decide +kernel)) (
    empty))))))))))
theorem t895 : Blocks (decode 8 22211110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t212 (by decide +kernel)) (
    each (step 1 765843210 587643210 t438 (by decide +kernel)) (
    each (step 2 876543210 876543210 t445 (by decide +kernel)) (
    each (step 3 876543210 876543210 t446 (by decide +kernel)) (
    each (step 4 876542310 876542310 t446 (by decide +kernel)) (
    each (step 5 876532410 876524310 t446 (by decide +kernel)) (
    each (step 6 876543210 876543210 t447 (by decide +kernel)) (
    each (step 7 875643210 875643210 t447 (by decide +kernel)) (
    each (step 8 865743210 857643210 t447 (by decide +kernel)) (
    empty))))))))))
theorem t896 : Blocks (decode 8 32211110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t213 (by decide +kernel)) (
    each (step 1 765843210 587643210 t439 (by decide +kernel)) (
    each (step 2 786543210 786543210 t446 (by decide +kernel)) (
    each (step 3 876543210 876543210 t448 (by decide +kernel)) (
    each (step 4 876543210 876543210 t449 (by decide +kernel)) (
    each (step 5 876534210 876534210 t449 (by decide +kernel)) (
    each (step 6 876543210 876543210 t450 (by decide +kernel)) (
    each (step 7 875643210 875643210 t450 (by decide +kernel)) (
    each (step 8 865743120 857643120 t454 (by decide +kernel)) (
    empty))))))))))
theorem t897 : Blocks (decode 8 62211110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t214 (by decide +kernel)) (
    each (step 1 765843210 587643210 t440 (by decide +kernel)) (
    each (step 2 786543210 786543210 t447 (by decide +kernel)) (
    each (step 3 786543210 786543210 t450 (by decide +kernel)) (
    each (step 4 786542310 786542310 t450 (by decide +kernel)) (
    each (step 5 786532410 786524310 t450 (by decide +kernel)) (
    each (step 6 876543210 876543210 t451 (by decide +kernel)) (
    each (step 7 876543210 876543210 t452 (by decide +kernel)) (
    each (step 8 876543210 876543210 t453 (by decide +kernel)) (
    empty))))))))))
theorem t898 : Blocks (decode 8 43211110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t215 (by decide +kernel)) (
    each (step 1 765843210 587643210 t441 (by decide +kernel)) (
    each (step 2 768543210 687543210 t449 (by decide +kernel)) (
    each (step 3 758643120 685743120 t449 (by decide +kernel)) (
    each (step 4 658742130 658741320 t449 (by decide +kernel)) (
    each (step 5 876543210 876543210 t455 (by decide +kernel)) (
    each (step 6 876543210 876543210 t456 (by decide +kernel)) (
    each (step 7 875643120 875643120 t456 (by decide +kernel)) (
    each (step 8 865742130 857641320 t456 (by decide +kernel)) (
    empty))))))))))
theorem t899 : Blocks (decode 8 63211110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t216 (by decide +kernel)) (
    each (step 1 765843210 587643210 t442 (by decide +kernel)) (
    each (step 2 768543210 687543210 t450 (by decide +kernel)) (
    each (step 3 786543210 786543210 t454 (by decide +kernel)) (
    each (step 4 786543210 786543210 t456 (by decide +kernel)) (
    each (step 5 786534210 786534210 t456 (by decide +kernel)) (
    each (step 6 876543210 876543210 t457 (by decide +kernel)) (
    each (step 7 876543210 876543210 t458 (by decide +kernel)) (
    each (step 8 876543210 876543210 t459 (by decide +kernel)) (
    empty))))))))))
theorem t900 : Blocks (decode 8 66211110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t217 (by decide +kernel)) (
    each (step 1 765843210 587643210 t443 (by decide +kernel)) (
    each (step 2 768543210 687543210 t451 (by decide +kernel)) (
    each (step 3 768543210 687543210 t457 (by decide +kernel)) (
    each (step 4 768542310 687542310 t457 (by decide +kernel)) (
    each (step 5 768532410 687524310 t457 (by decide +kernel)) (
    each (step 6 876543210 876543210 t460 (by decide +kernel)) (
    each (step 7 876543210 876543210 t461 (by decide +kernel)) (
    each (step 8 867543210 867543210 t461 (by decide +kernel)) (
    empty))))))))))
theorem t901 : Blocks (decode 8 76211110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t218 (by decide +kernel)) (
    each (step 1 765843210 587643210 t444 (by decide +kernel)) (
    each (step 2 768543210 687543210 t453 (by decide +kernel)) (
    each (step 3 768543210 687543210 t459 (by decide +kernel)) (
    each (step 4 768542310 687542310 t459 (by decide +kernel)) (
    each (step 5 768532410 687524310 t459 (by decide +kernel)) (
    each (step 6 786543210 786543210 t461 (by decide +kernel)) (
    each (step 7 876543210 876543210 t462 (by decide +kernel)) (
    each (step 8 876543210 876543210 t463 (by decide +kernel)) (
    empty))))))))))
theorem t902 : Blocks (decode 8 22221110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t236 (by decide +kernel)) (
    each (step 1 765483210 487653210 t445 (by decide +kernel)) (
    each (step 2 876543210 876543210 t464 (by decide +kernel)) (
    each (step 3 876543210 876543210 t465 (by decide +kernel)) (
    each (step 4 876542310 876542310 t465 (by decide +kernel)) (
    each (step 5 876543210 876543210 t466 (by decide +kernel)) (
    each (step 6 876453210 876453210 t466 (by decide +kernel)) (
    each (step 7 875463210 874653210 t466 (by decide +kernel)) (
    each (step 8 865473210 847653210 t466 (by decide +kernel)) (
    empty))))))))))
theorem t903 : Blocks (decode 8 32221110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t237 (by decide +kernel)) (
    each (step 1 765483210 487653210 t446 (by decide +kernel)) (
    each (step 2 786543210 786543210 t465 (by decide +kernel)) (
    each (step 3 876543210 876543210 t467 (by decide +kernel)) (
    each (step 4 876543210 876543210 t468 (by decide +kernel)) (
    each (step 5 876543210 876543210 t469 (by decide +kernel)) (
    each (step 6 876453210 876453210 t469 (by decide +kernel)) (
    each (step 7 875463210 874653210 t469 (by decide +kernel)) (
    each (step 8 876543210 876543210 t470 (by decide +kernel)) (
    empty))))))))))
theorem t904 : Blocks (decode 8 52221110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t238 (by decide +kernel)) (
    each (step 1 765483210 487653210 t447 (by decide +kernel)) (
    each (step 2 786543210 786543210 t466 (by decide +kernel)) (
    each (step 3 786543210 786543210 t469 (by decide +kernel)) (
    each (step 4 786542310 786542310 t469 (by decide +kernel)) (
    each (step 5 876543210 876543210 t471 (by decide +kernel)) (
    each (step 6 876543210 876543210 t472 (by decide +kernel)) (
    each (step 7 875643210 875643210 t472 (by decide +kernel)) (
    each (step 8 876543210 876543210 t473 (by decide +kernel)) (
    empty))))))))))
theorem t905 : Blocks (decode 8 33221110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t239 (by decide +kernel)) (
    each (step 1 765483210 487653210 t448 (by decide +kernel)) (
    each (step 2 768543210 687543210 t467 (by decide +kernel)) (
    each (step 3 548763120 654873120 t467 (by decide +kernel)) (
    each (step 4 876543210 876543210 t474 (by decide +kernel)) (
    each (step 5 876543210 876543210 t475 (by decide +kernel)) (
    each (step 6 876453210 876453210 t475 (by decide +kernel)) (
    each (step 7 854763120 854763120 t475 (by decide +kernel)) (
    each (step 8 854673120 845763120 t475 (by decide +kernel)) (
    empty))))))))))
theorem t906 : Blocks (decode 8 43221110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t240 (by decide +kernel)) (
    each (step 1 765483210 487653210 t449 (by decide +kernel)) (
    each (step 2 768543210 687543210 t468 (by decide +kernel)) (
    each (step 3 786543210 786543210 t474 (by decide +kernel)) (
    each (step 4 687542310 768542310 t474 (by decide +kernel)) (
    each (step 5 876543210 876543210 t476 (by decide +kernel)) (
    each (step 6 876453210 876453210 t476 (by decide +kernel)) (
    each (step 7 875463120 874653120 t487 (by decide +kernel)) (
    each (step 8 865472130 847651320 t487 (by decide +kernel)) (
    empty))))))))))
theorem t907 : Blocks (decode 8 53221110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t241 (by decide +kernel)) (
    each (step 1 765483210 487653210 t450 (by decide +kernel)) (
    each (step 2 768543210 687543210 t469 (by decide +kernel)) (
    each (step 3 786543210 786543210 t475 (by decide +kernel)) (
    each (step 4 786543210 786543210 t476 (by decide +kernel)) (
    each (step 5 876543210 876543210 t477 (by decide +kernel)) (
    each (step 6 876543210 876543210 t478 (by decide +kernel)) (
    each (step 7 876543210 876543210 t479 (by decide +kernel)) (
    each (step 8 876543210 876543210 t480 (by decide +kernel)) (
    empty))))))))))
theorem t908 : Blocks (decode 8 55221110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t242 (by decide +kernel)) (
    each (step 1 765483210 487653210 t451 (by decide +kernel)) (
    each (step 2 768543210 687543210 t471 (by decide +kernel)) (
    each (step 3 768543210 687543210 t477 (by decide +kernel)) (
    each (step 4 768542310 687542310 t477 (by decide +kernel)) (
    each (step 5 876543210 876543210 t481 (by decide +kernel)) (
    each (step 6 876543210 876543210 t482 (by decide +kernel)) (
    each (step 7 876543210 876543210 t483 (by decide +kernel)) (
    each (step 8 867543210 867543210 t483 (by decide +kernel)) (
    empty))))))))))
theorem t909 : Blocks (decode 8 65221110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t243 (by decide +kernel)) (
    each (step 1 765483210 487653210 t452 (by decide +kernel)) (
    each (step 2 768543210 687543210 t472 (by decide +kernel)) (
    each (step 3 768543210 687543210 t478 (by decide +kernel)) (
    each (step 4 768542310 687542310 t478 (by decide +kernel)) (
    each (step 5 786543210 786543210 t482 (by decide +kernel)) (
    each (step 6 687453210 768453210 t482 (by decide +kernel)) (
    each (step 7 876543210 876543210 t484 (by decide +kernel)) (
    each (step 8 867453210 867453210 t484 (by decide +kernel)) (
    empty))))))))))
theorem t910 : Blocks (decode 8 75221110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t244 (by decide +kernel)) (
    each (step 1 765483210 487653210 t453 (by decide +kernel)) (
    each (step 2 768543210 687543210 t473 (by decide +kernel)) (
    each (step 3 768543210 687543210 t480 (by decide +kernel)) (
    each (step 4 768542310 687542310 t480 (by decide +kernel)) (
    each (step 5 786543210 786543210 t483 (by decide +kernel)) (
    each (step 6 786543210 786543210 t484 (by decide +kernel)) (
    each (step 7 876543210 876543210 t485 (by decide +kernel)) (
    each (step 8 876543210 876543210 t486 (by decide +kernel)) (
    empty))))))))))
theorem t911 : Blocks (decode 8 53321110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t245 (by decide +kernel)) (
    each (step 1 765483210 487653210 t454 (by decide +kernel)) (
    each (step 2 765843210 587643210 t475 (by decide +kernel)) (
    each (step 3 748653120 685473120 t470 (by decide +kernel)) (
    each (step 4 786543210 786543210 t487 (by decide +kernel)) (
    each (step 5 876543210 876543210 t488 (by decide +kernel)) (
    each (step 6 784653120 785463120 t479 (by decide +kernel)) (
    each (step 7 784563120 784563120 t479 (by decide +kernel)) (
    each (step 8 876543210 876543210 t489 (by decide +kernel)) (
    empty))))))))))
theorem t912 : Blocks (decode 8 54321110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t246 (by decide +kernel)) (
    each (step 1 765483210 487653210 t456 (by decide +kernel)) (
    each (step 2 765843210 587643210 t476 (by decide +kernel)) (
    each (step 3 768543210 687543210 t487 (by decide +kernel)) (
    each (step 4 758642310 685742310 t487 (by decide +kernel)) (
    each (step 5 876543210 876543210 t490 (by decide +kernel)) (
    each (step 6 876543210 876543210 t491 (by decide +kernel)) (
    each (step 7 875642310 875642310 t491 (by decide +kernel)) (
    each (step 8 876543210 876543210 t492 (by decide +kernel)) (
    empty))))))))))
theorem t913 : Blocks (decode 8 55321110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t247 (by decide +kernel)) (
    each (step 1 765483210 487653210 t457 (by decide +kernel)) (
    each (step 2 765843210 587643210 t477 (by decide +kernel)) (
    each (step 3 768543210 687543210 t488 (by decide +kernel)) (
    each (step 4 768543210 687543210 t490 (by decide +kernel)) (
    each (step 5 876543210 876543210 t493 (by decide +kernel)) (
    each (step 6 876543210 876543210 t494 (by decide +kernel)) (
    each (step 7 876543210 876543210 t495 (by decide +kernel)) (
    each (step 8 867543210 867543210 t495 (by decide +kernel)) (
    empty))))))))))
theorem t914 : Blocks (decode 8 65321110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t248 (by decide +kernel)) (
    each (step 1 765483210 487653210 t458 (by decide +kernel)) (
    each (step 2 765843210 587643210 t479 (by decide +kernel)) (
    each (step 3 674853120 578463120 t479 (by decide +kernel)) (
    each (step 4 768543210 687543210 t491 (by decide +kernel)) (
    each (step 5 786543210 786543210 t494 (by decide +kernel)) (
    each (step 6 687453120 768453120 t494 (by decide +kernel)) (
    each (step 7 876543210 876543210 t496 (by decide +kernel)) (
    each (step 8 867453120 867453120 t496 (by decide +kernel)) (
    empty))))))))))
theorem t915 : Blocks (decode 8 75321110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t249 (by decide +kernel)) (
    each (step 1 765483210 487653210 t459 (by decide +kernel)) (
    each (step 2 765843210 587643210 t480 (by decide +kernel)) (
    each (step 3 768543210 687543210 t489 (by decide +kernel)) (
    each (step 4 768543210 687543210 t492 (by decide +kernel)) (
    each (step 5 786543210 786543210 t495 (by decide +kernel)) (
    each (step 6 786543210 786543210 t496 (by decide +kernel)) (
    each (step 7 876543210 876543210 t497 (by decide +kernel)) (
    each (step 8 876543210 876543210 t498 (by decide +kernel)) (
    empty))))))))))
theorem t916 : Blocks (decode 8 55521110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t250 (by decide +kernel)) (
    each (step 1 765483210 487653210 t460 (by decide +kernel)) (
    each (step 2 765843210 587643210 t481 (by decide +kernel)) (
    each (step 3 765843210 587643210 t493 (by decide +kernel)) (
    each (step 4 765842310 587642310 t493 (by decide +kernel)) (
    each (step 5 876543210 876543210 t499 (by decide +kernel)) (
    each (step 6 876543210 876543210 t500 (by decide +kernel)) (
    each (step 7 875643210 875643210 t500 (by decide +kernel)) (
    each (step 8 865743210 857643210 t500 (by decide +kernel)) (
    empty))))))))))
theorem t917 : Blocks (decode 8 65521110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t251 (by decide +kernel)) (
    each (step 1 765483210 487653210 t461 (by decide +kernel)) (
    each (step 2 765843210 587643210 t483 (by decide +kernel)) (
    each (step 3 765843210 587643210 t495 (by decide +kernel)) (
    each (step 4 765842310 587642310 t495 (by decide +kernel)) (
    each (step 5 786543210 786543210 t500 (by decide +kernel)) (
    each (step 6 876543210 876543210 t501 (by decide +kernel)) (
    each (step 7 876543210 876543210 t502 (by decide +kernel)) (
    each (step 8 876543210 876543210 t503 (by decide +kernel)) (
    empty))))))))))
theorem t918 : Blocks (decode 8 66521110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t252 (by decide +kernel)) (
    each (step 1 765483210 487653210 t462 (by decide +kernel)) (
    each (step 2 765843210 587643210 t485 (by decide +kernel)) (
    each (step 3 765843210 587643210 t497 (by decide +kernel)) (
    each (step 4 765842310 587642310 t497 (by decide +kernel)) (
    each (step 5 768543210 687543210 t501 (by decide +kernel)) (
    each (step 6 876543210 876543210 t504 (by decide +kernel)) (
    each (step 7 876543210 876543210 t505 (by decide +kernel)) (
    each (step 8 867543210 867543210 t505 (by decide +kernel)) (
    empty))))))))))
theorem t919 : Blocks (decode 8 76521110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t253 (by decide +kernel)) (
    each (step 1 765483210 487653210 t463 (by decide +kernel)) (
    each (step 2 765843210 587643210 t486 (by decide +kernel)) (
    each (step 3 765843210 587643210 t498 (by decide +kernel)) (
    each (step 4 765842310 587642310 t498 (by decide +kernel)) (
    each (step 5 768543210 687543210 t503 (by decide +kernel)) (
    each (step 6 786543210 786543210 t505 (by decide +kernel)) (
    each (step 7 876543210 876543210 t506 (by decide +kernel)) (
    each (step 8 876543210 876543210 t507 (by decide +kernel)) (
    empty))))))))))
theorem t920 : Blocks (decode 8 22222110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t294 (by decide +kernel)) (
    each (step 1 765438210 387654210 t464 (by decide +kernel)) (
    each (step 2 876543210 876543210 t508 (by decide +kernel)) (
    each (step 3 876543210 876543210 t509 (by decide +kernel)) (
    each (step 4 876543210 876543210 t510 (by decide +kernel)) (
    each (step 5 876534210 876534210 t510 (by decide +kernel)) (
    each (step 6 876435210 876354210 t510 (by decide +kernel)) (
    each (step 7 875436210 873654210 t510 (by decide +kernel)) (
    each (step 8 865437210 837654210 t510 (by decide +kernel)) (
    empty))))))))))
theorem t921 : Blocks (decode 8 32222110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t295 (by decide +kernel)) (
    each (step 1 765438210 387654210 t465 (by decide +kernel)) (
    each (step 2 786543210 786543210 t509 (by decide +kernel)) (
    each (step 3 876543210 876543210 t511 (by decide +kernel)) (
    each (step 4 876543210 876543210 t512 (by decide +kernel)) (
    each (step 5 876534210 876534210 t512 (by decide +kernel)) (
    each (step 6 876435210 876354210 t512 (by decide +kernel)) (
    each (step 7 875436210 873654210 t512 (by decide +kernel)) (
    each (step 8 876543210 876543210 t513 (by decide +kernel)) (
    empty))))))))))
theorem t922 : Blocks (decode 8 42222110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t296 (by decide +kernel)) (
    each (step 1 765438210 387654210 t466 (by decide +kernel)) (
    each (step 2 786543210 786543210 t510 (by decide +kernel)) (
    each (step 3 786543210 786543210 t512 (by decide +kernel)) (
    each (step 4 876543210 876543210 t514 (by decide +kernel)) (
    each (step 5 876543210 876543210 t515 (by decide +kernel)) (
    each (step 6 876453210 876453210 t515 (by decide +kernel)) (
    each (step 7 875463210 874653210 t515 (by decide +kernel)) (
    each (step 8 876543210 876543210 t516 (by decide +kernel)) (
    empty))))))))))
theorem t923 : Blocks (decode 8 33222110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t297 (by decide +kernel)) (
    each (step 1 765438210 387654210 t467 (by decide +kernel)) (
    each (step 2 768543210 687543210 t511 (by decide +kernel)) (
    each (step 3 876543210 876543210 t517 (by decide +kernel)) (
    each (step 4 876543210 876543210 t518 (by decide +kernel)) (
    each (step 5 876534210 876534210 t518 (by decide +kernel)) (
    each (step 6 876435210 876354210 t518 (by decide +kernel)) (
    each (step 7 854376120 843765120 t530 (by decide +kernel)) (
    each (step 8 854367120 834765120 t530 (by decide +kernel)) (
    empty))))))))))
theorem t924 : Blocks (decode 8 43222110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t298 (by decide +kernel)) (
    each (step 1 765438210 387654210 t469 (by decide +kernel)) (
    each (step 2 768543210 687543210 t512 (by decide +kernel)) (
    each (step 3 786543210 786543210 t518 (by decide +kernel)) (
    each (step 4 876543210 876543210 t519 (by decide +kernel)) (
    each (step 5 876543210 876543210 t520 (by decide +kernel)) (
    each (step 6 876453210 876453210 t520 (by decide +kernel)) (
    each (step 7 876543210 876543210 t521 (by decide +kernel)) (
    each (step 8 876543210 876543210 t522 (by decide +kernel)) (
    empty))))))))))
theorem t925 : Blocks (decode 8 73222110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t299 (by decide +kernel)) (
    each (step 1 765438210 387654210 t470 (by decide +kernel)) (
    each (step 2 768543210 687543210 t513 (by decide +kernel)) (
    each (step 3 754386120 483765120 t530 (by decide +kernel)) (
    each (step 4 786543210 786543210 t521 (by decide +kernel)) (
    each (step 5 786534210 786534210 t521 (by decide +kernel)) (
    each (step 6 786435210 786354210 t521 (by decide +kernel)) (
    each (step 7 875436120 873654120 t560 (by decide +kernel)) (
    each (step 8 875436120 873654120 t561 (by decide +kernel)) (
    empty))))))))))
theorem t926 : Blocks (decode 8 44222110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t300 (by decide +kernel)) (
    each (step 1 765438210 387654210 t471 (by decide +kernel)) (
    each (step 2 768543210 687543210 t514 (by decide +kernel)) (
    each (step 3 768543210 687543210 t519 (by decide +kernel)) (
    each (step 4 876543210 876543210 t523 (by decide +kernel)) (
    each (step 5 876543210 876543210 t524 (by decide +kernel)) (
    each (step 6 876453210 876453210 t524 (by decide +kernel)) (
    each (step 7 876543210 876543210 t525 (by decide +kernel)) (
    each (step 8 867543210 867543210 t525 (by decide +kernel)) (
    empty))))))))))
theorem t927 : Blocks (decode 8 54222110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t301 (by decide +kernel)) (
    each (step 1 765438210 387654210 t472 (by decide +kernel)) (
    each (step 2 768543210 687543210 t515 (by decide +kernel)) (
    each (step 3 768543210 687543210 t520 (by decide +kernel)) (
    each (step 4 786543210 786543210 t524 (by decide +kernel)) (
    each (step 5 687534210 768534210 t524 (by decide +kernel)) (
    each (step 6 876543210 876543210 t526 (by decide +kernel)) (
    each (step 7 876543210 876543210 t527 (by decide +kernel)) (
    each (step 8 867534210 867534210 t527 (by decide +kernel)) (
    empty))))))))))
theorem t928 : Blocks (decode 8 74222110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t302 (by decide +kernel)) (
    each (step 1 765438210 387654210 t473 (by decide +kernel)) (
    each (step 2 768543210 687543210 t516 (by decide +kernel)) (
    each (step 3 768543210 687543210 t522 (by decide +kernel)) (
    each (step 4 786543210 786543210 t525 (by decide +kernel)) (
    each (step 5 786543210 786543210 t527 (by decide +kernel)) (
    each (step 6 786453210 786453210 t527 (by decide +kernel)) (
    each (step 7 876543210 876543210 t528 (by decide +kernel)) (
    each (step 8 876543210 876543210 t529 (by decide +kernel)) (
    empty))))))))))
theorem t929 : Blocks (decode 8 43322110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t303 (by decide +kernel)) (
    each (step 1 765438210 387654210 t475 (by decide +kernel)) (
    each (step 2 765843210 587643210 t518 (by decide +kernel)) (
    each (step 3 786543210 786543210 t530 (by decide +kernel)) (
    each (step 4 876543210 876543210 t531 (by decide +kernel)) (
    each (step 5 876543210 876543210 t532 (by decide +kernel)) (
    each (step 6 876543210 876543210 t533 (by decide +kernel)) (
    each (step 7 875643210 875643210 t533 (by decide +kernel)) (
    each (step 8 876543210 876543210 t534 (by decide +kernel)) (
    empty))))))))))
theorem t930 : Blocks (decode 8 44322110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t304 (by decide +kernel)) (
    each (step 1 765438210 387654210 t477 (by decide +kernel)) (
    each (step 2 765843210 587643210 t519 (by decide +kernel)) (
    each (step 3 768543210 687543210 t531 (by decide +kernel)) (
    each (step 4 876543210 876543210 t535 (by decide +kernel)) (
    each (step 5 876543210 876543210 t536 (by decide +kernel)) (
    each (step 6 876543210 876543210 t537 (by decide +kernel)) (
    each (step 7 876543210 876543210 t538 (by decide +kernel)) (
    each (step 8 867543210 867543210 t538 (by decide +kernel)) (
    empty))))))))))
theorem t931 : Blocks (decode 8 54322110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t305 (by decide +kernel)) (
    each (step 1 765438210 387654210 t478 (by decide +kernel)) (
    each (step 2 765843210 587643210 t520 (by decide +kernel)) (
    each (step 3 768543210 687543210 t532 (by decide +kernel)) (
    each (step 4 786543210 786543210 t536 (by decide +kernel)) (
    each (step 5 687534210 768534210 t536 (by decide +kernel)) (
    each (step 6 876543210 876543210 t539 (by decide +kernel)) (
    each (step 7 876543210 876543210 t540 (by decide +kernel)) (
    each (step 8 867534210 867534210 t540 (by decide +kernel)) (
    empty))))))))))
theorem t932 : Blocks (decode 8 64322110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t306 (by decide +kernel)) (
    each (step 1 765438210 387654210 t479 (by decide +kernel)) (
    each (step 2 765843210 587643210 t521 (by decide +kernel)) (
    each (step 3 768543210 687543210 t533 (by decide +kernel)) (
    each (step 4 786543210 786543210 t537 (by decide +kernel)) (
    each (step 5 786543210 786543210 t539 (by decide +kernel)) (
    each (step 6 687435120 768354120 t563 (by decide +kernel)) (
    each (step 7 876543210 876543210 t541 (by decide +kernel)) (
    each (step 8 867435120 867354120 t565 (by decide +kernel)) (
    empty))))))))))
theorem t933 : Blocks (decode 8 74322110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t307 (by decide +kernel)) (
    each (step 1 765438210 387654210 t480 (by decide +kernel)) (
    each (step 2 765843210 587643210 t522 (by decide +kernel)) (
    each (step 3 768543210 687543210 t534 (by decide +kernel)) (
    each (step 4 786543210 786543210 t538 (by decide +kernel)) (
    each (step 5 786543210 786543210 t540 (by decide +kernel)) (
    each (step 6 786543210 786543210 t541 (by decide +kernel)) (
    each (step 7 876543210 876543210 t542 (by decide +kernel)) (
    each (step 8 876543210 876543210 t543 (by decide +kernel)) (
    empty))))))))))
theorem t934 : Blocks (decode 8 44422110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t308 (by decide +kernel)) (
    each (step 1 765438210 387654210 t481 (by decide +kernel)) (
    each (step 2 765843210 587643210 t523 (by decide +kernel)) (
    each (step 3 765843210 587643210 t535 (by decide +kernel)) (
    each (step 4 876543210 876543210 t544 (by decide +kernel)) (
    each (step 5 876543210 876543210 t545 (by decide +kernel)) (
    each (step 6 876543210 876543210 t546 (by decide +kernel)) (
    each (step 7 875643210 875643210 t546 (by decide +kernel)) (
    each (step 8 865743210 857643210 t546 (by decide +kernel)) (
    empty))))))))))
theorem t935 : Blocks (decode 8 54422110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t309 (by decide +kernel)) (
    each (step 1 765438210 387654210 t482 (by decide +kernel)) (
    each (step 2 765843210 587643210 t524 (by decide +kernel)) (
    each (step 3 765843210 587643210 t536 (by decide +kernel)) (
    each (step 4 786543210 786543210 t545 (by decide +kernel)) (
    each (step 5 876543210 876543210 t547 (by decide +kernel)) (
    each (step 6 876543210 876543210 t548 (by decide +kernel)) (
    each (step 7 875643210 875643210 t548 (by decide +kernel)) (
    each (step 8 865734210 857634210 t552 (by decide +kernel)) (
    empty))))))))))
theorem t936 : Blocks (decode 8 64422110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t310 (by decide +kernel)) (
    each (step 1 765438210 387654210 t483 (by decide +kernel)) (
    each (step 2 765843210 587643210 t525 (by decide +kernel)) (
    each (step 3 765843210 587643210 t538 (by decide +kernel)) (
    each (step 4 786543210 786543210 t546 (by decide +kernel)) (
    each (step 5 786543210 786543210 t548 (by decide +kernel)) (
    each (step 6 876543210 876543210 t549 (by decide +kernel)) (
    each (step 7 876543210 876543210 t550 (by decide +kernel)) (
    each (step 8 876543210 876543210 t551 (by decide +kernel)) (
    empty))))))))))
theorem t937 : Blocks (decode 8 65422110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t311 (by decide +kernel)) (
    each (step 1 765438210 387654210 t484 (by decide +kernel)) (
    each (step 2 765843210 587643210 t527 (by decide +kernel)) (
    each (step 3 765843210 587643210 t540 (by decide +kernel)) (
    each (step 4 768543210 687543210 t548 (by decide +kernel)) (
    each (step 5 786543210 786543210 t552 (by decide +kernel)) (
    each (step 6 876543210 876543210 t553 (by decide +kernel)) (
    each (step 7 876543210 876543210 t554 (by decide +kernel)) (
    each (step 8 876543210 876543210 t555 (by decide +kernel)) (
    empty))))))))))
theorem t938 : Blocks (decode 8 66422110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t312 (by decide +kernel)) (
    each (step 1 765438210 387654210 t485 (by decide +kernel)) (
    each (step 2 765843210 587643210 t528 (by decide +kernel)) (
    each (step 3 765843210 587643210 t542 (by decide +kernel)) (
    each (step 4 768543210 687543210 t549 (by decide +kernel)) (
    each (step 5 768543210 687543210 t553 (by decide +kernel)) (
    each (step 6 876543210 876543210 t556 (by decide +kernel)) (
    each (step 7 876543210 876543210 t557 (by decide +kernel)) (
    each (step 8 867543210 867543210 t557 (by decide +kernel)) (
    empty))))))))))
theorem t939 : Blocks (decode 8 76422110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t313 (by decide +kernel)) (
    each (step 1 765438210 387654210 t486 (by decide +kernel)) (
    each (step 2 765843210 587643210 t529 (by decide +kernel)) (
    each (step 3 765843210 587643210 t543 (by decide +kernel)) (
    each (step 4 768543210 687543210 t551 (by decide +kernel)) (
    each (step 5 768543210 687543210 t555 (by decide +kernel)) (
    each (step 6 786543210 786543210 t557 (by decide +kernel)) (
    each (step 7 876543210 876543210 t558 (by decide +kernel)) (
    each (step 8 876543210 876543210 t559 (by decide +kernel)) (
    empty))))))))))
theorem t940 : Blocks (decode 8 44332110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t314 (by decide +kernel)) (
    each (step 1 765438210 387654210 t488 (by decide +kernel)) (
    each (step 2 765483210 487653210 t531 (by decide +kernel)) (
    each (step 3 768543210 687543210 t560 (by decide +kernel)) (
    each (step 4 876543210 876543210 t562 (by decide +kernel)) (
    each (step 5 876543210 876543210 t563 (by decide +kernel)) (
    each (step 6 876453210 876453210 t563 (by decide +kernel)) (
    each (step 7 876543210 876543210 t564 (by decide +kernel)) (
    each (step 8 867543210 867543210 t564 (by decide +kernel)) (
    empty))))))))))
theorem t941 : Blocks (decode 8 74332110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t315 (by decide +kernel)) (
    each (step 1 765438210 387654210 t489 (by decide +kernel)) (
    each (step 2 765483210 487653210 t534 (by decide +kernel)) (
    each (step 3 768543210 687543210 t561 (by decide +kernel)) (
    each (step 4 786543210 786543210 t564 (by decide +kernel)) (
    each (step 5 786543210 786543210 t565 (by decide +kernel)) (
    each (step 6 786453210 786453210 t565 (by decide +kernel)) (
    each (step 7 876543210 876543210 t566 (by decide +kernel)) (
    each (step 8 876543210 876543210 t567 (by decide +kernel)) (
    empty))))))))))
theorem t942 : Blocks (decode 8 44432110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t316 (by decide +kernel)) (
    each (step 1 765438210 387654210 t493 (by decide +kernel)) (
    each (step 2 765483210 487653210 t535 (by decide +kernel)) (
    each (step 3 765843210 587643210 t562 (by decide +kernel)) (
    each (step 4 876543210 876543210 t568 (by decide +kernel)) (
    each (step 5 876543210 876543210 t569 (by decide +kernel)) (
    each (step 6 876543210 876543210 t570 (by decide +kernel)) (
    each (step 7 875643210 875643210 t570 (by decide +kernel)) (
    each (step 8 865743210 857643210 t570 (by decide +kernel)) (
    empty))))))))))
theorem t943 : Blocks (decode 8 54432110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t317 (by decide +kernel)) (
    each (step 1 765438210 387654210 t494 (by decide +kernel)) (
    each (step 2 765483210 487653210 t537 (by decide +kernel)) (
    each (step 3 765843210 587643210 t563 (by decide +kernel)) (
    each (step 4 786543210 786543210 t569 (by decide +kernel)) (
    each (step 5 876543210 876543210 t571 (by decide +kernel)) (
    each (step 6 876543210 876543210 t572 (by decide +kernel)) (
    each (step 7 875643210 875643210 t572 (by decide +kernel)) (
    each (step 8 865734120 857634120 t576 (by decide +kernel)) (
    empty))))))))))
theorem t944 : Blocks (decode 8 64432110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t318 (by decide +kernel)) (
    each (step 1 765438210 387654210 t495 (by decide +kernel)) (
    each (step 2 765483210 487653210 t538 (by decide +kernel)) (
    each (step 3 765843210 587643210 t564 (by decide +kernel)) (
    each (step 4 786543210 786543210 t570 (by decide +kernel)) (
    each (step 5 786543210 786543210 t572 (by decide +kernel)) (
    each (step 6 876543210 876543210 t573 (by decide +kernel)) (
    each (step 7 876543210 876543210 t574 (by decide +kernel)) (
    each (step 8 876543210 876543210 t575 (by decide +kernel)) (
    empty))))))))))
theorem t945 : Blocks (decode 8 65432110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t319 (by decide +kernel)) (
    each (step 1 765438210 387654210 t496 (by decide +kernel)) (
    each (step 2 765483210 487653210 t541 (by decide +kernel)) (
    each (step 3 765843210 587643210 t565 (by decide +kernel)) (
    each (step 4 768543210 687543210 t572 (by decide +kernel)) (
    each (step 5 786543210 786543210 t576 (by decide +kernel)) (
    each (step 6 876543210 876543210 t577 (by decide +kernel)) (
    each (step 7 876543210 876543210 t578 (by decide +kernel)) (
    each (step 8 876543210 876543210 t579 (by decide +kernel)) (
    empty))))))))))
theorem t946 : Blocks (decode 8 66432110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t320 (by decide +kernel)) (
    each (step 1 765438210 387654210 t497 (by decide +kernel)) (
    each (step 2 765483210 487653210 t542 (by decide +kernel)) (
    each (step 3 765843210 587643210 t566 (by decide +kernel)) (
    each (step 4 768543210 687543210 t573 (by decide +kernel)) (
    each (step 5 768543210 687543210 t577 (by decide +kernel)) (
    each (step 6 876543210 876543210 t580 (by decide +kernel)) (
    each (step 7 876543210 876543210 t581 (by decide +kernel)) (
    each (step 8 867543210 867543210 t581 (by decide +kernel)) (
    empty))))))))))
theorem t947 : Blocks (decode 8 76432110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t321 (by decide +kernel)) (
    each (step 1 765438210 387654210 t498 (by decide +kernel)) (
    each (step 2 765483210 487653210 t543 (by decide +kernel)) (
    each (step 3 765843210 587643210 t567 (by decide +kernel)) (
    each (step 4 768543210 687543210 t575 (by decide +kernel)) (
    each (step 5 768543210 687543210 t579 (by decide +kernel)) (
    each (step 6 786543210 786543210 t581 (by decide +kernel)) (
    each (step 7 876543210 876543210 t582 (by decide +kernel)) (
    each (step 8 876543210 876543210 t583 (by decide +kernel)) (
    empty))))))))))
theorem t948 : Blocks (decode 8 44442110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t322 (by decide +kernel)) (
    each (step 1 765438210 387654210 t499 (by decide +kernel)) (
    each (step 2 765483210 487653210 t544 (by decide +kernel)) (
    each (step 3 765483210 487653210 t568 (by decide +kernel)) (
    each (step 4 876543210 876543210 t584 (by decide +kernel)) (
    each (step 5 876543210 876543210 t585 (by decide +kernel)) (
    each (step 6 876453210 876453210 t585 (by decide +kernel)) (
    each (step 7 875463210 874653210 t585 (by decide +kernel)) (
    each (step 8 865473210 847653210 t585 (by decide +kernel)) (
    empty))))))))))
theorem t949 : Blocks (decode 8 54442110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t323 (by decide +kernel)) (
    each (step 1 765438210 387654210 t500 (by decide +kernel)) (
    each (step 2 765483210 487653210 t546 (by decide +kernel)) (
    each (step 3 765483210 487653210 t570 (by decide +kernel)) (
    each (step 4 786543210 786543210 t585 (by decide +kernel)) (
    each (step 5 876543210 876543210 t586 (by decide +kernel)) (
    each (step 6 876543210 876543210 t587 (by decide +kernel)) (
    each (step 7 875643210 875643210 t587 (by decide +kernel)) (
    each (step 8 876543210 876543210 t588 (by decide +kernel)) (
    empty))))))))))
theorem t950 : Blocks (decode 8 55442110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t324 (by decide +kernel)) (
    each (step 1 765438210 387654210 t501 (by decide +kernel)) (
    each (step 2 765483210 487653210 t549 (by decide +kernel)) (
    each (step 3 765483210 487653210 t573 (by decide +kernel)) (
    each (step 4 768543210 687543210 t586 (by decide +kernel)) (
    each (step 5 876543210 876543210 t589 (by decide +kernel)) (
    each (step 6 876543210 876543210 t590 (by decide +kernel)) (
    each (step 7 876543210 876543210 t591 (by decide +kernel)) (
    each (step 8 867543210 867543210 t591 (by decide +kernel)) (
    empty))))))))))
theorem t951 : Blocks (decode 8 65442110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t325 (by decide +kernel)) (
    each (step 1 765438210 387654210 t502 (by decide +kernel)) (
    each (step 2 765483210 487653210 t550 (by decide +kernel)) (
    each (step 3 765483210 487653210 t574 (by decide +kernel)) (
    each (step 4 768543210 687543210 t587 (by decide +kernel)) (
    each (step 5 786543210 786543210 t590 (by decide +kernel)) (
    each (step 6 687453210 768453210 t590 (by decide +kernel)) (
    each (step 7 876543210 876543210 t592 (by decide +kernel)) (
    each (step 8 867453210 867453210 t592 (by decide +kernel)) (
    empty))))))))))
theorem t952 : Blocks (decode 8 75442110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t326 (by decide +kernel)) (
    each (step 1 765438210 387654210 t503 (by decide +kernel)) (
    each (step 2 765483210 487653210 t551 (by decide +kernel)) (
    each (step 3 765483210 487653210 t575 (by decide +kernel)) (
    each (step 4 768543210 687543210 t588 (by decide +kernel)) (
    each (step 5 786543210 786543210 t591 (by decide +kernel)) (
    each (step 6 786543210 786543210 t592 (by decide +kernel)) (
    each (step 7 876543210 876543210 t593 (by decide +kernel)) (
    each (step 8 876543210 876543210 t594 (by decide +kernel)) (
    empty))))))))))
theorem t953 : Blocks (decode 8 55542110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t327 (by decide +kernel)) (
    each (step 1 765438210 387654210 t504 (by decide +kernel)) (
    each (step 2 765483210 487653210 t556 (by decide +kernel)) (
    each (step 3 765483210 487653210 t580 (by decide +kernel)) (
    each (step 4 765843210 587643210 t589 (by decide +kernel)) (
    each (step 5 876543210 876543210 t595 (by decide +kernel)) (
    each (step 6 876543210 876543210 t596 (by decide +kernel)) (
    each (step 7 875643210 875643210 t596 (by decide +kernel)) (
    each (step 8 865743210 857643210 t596 (by decide +kernel)) (
    empty))))))))))
theorem t954 : Blocks (decode 8 65542110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t328 (by decide +kernel)) (
    each (step 1 765438210 387654210 t505 (by decide +kernel)) (
    each (step 2 765483210 487653210 t557 (by decide +kernel)) (
    each (step 3 765483210 487653210 t581 (by decide +kernel)) (
    each (step 4 765843210 587643210 t591 (by decide +kernel)) (
    each (step 5 786543210 786543210 t596 (by decide +kernel)) (
    each (step 6 876543210 876543210 t597 (by decide +kernel)) (
    each (step 7 876543210 876543210 t598 (by decide +kernel)) (
    each (step 8 876543210 876543210 t599 (by decide +kernel)) (
    empty))))))))))
theorem t955 : Blocks (decode 8 66542110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t329 (by decide +kernel)) (
    each (step 1 765438210 387654210 t506 (by decide +kernel)) (
    each (step 2 765483210 487653210 t558 (by decide +kernel)) (
    each (step 3 765483210 487653210 t582 (by decide +kernel)) (
    each (step 4 765843210 587643210 t593 (by decide +kernel)) (
    each (step 5 768543210 687543210 t597 (by decide +kernel)) (
    each (step 6 876543210 876543210 t600 (by decide +kernel)) (
    each (step 7 876543210 876543210 t601 (by decide +kernel)) (
    each (step 8 867543210 867543210 t601 (by decide +kernel)) (
    empty))))))))))
theorem t956 : Blocks (decode 8 76542110) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t330 (by decide +kernel)) (
    each (step 1 765438210 387654210 t507 (by decide +kernel)) (
    each (step 2 765483210 487653210 t559 (by decide +kernel)) (
    each (step 3 765483210 487653210 t583 (by decide +kernel)) (
    each (step 4 765843210 587643210 t594 (by decide +kernel)) (
    each (step 5 768543210 687543210 t599 (by decide +kernel)) (
    each (step 6 786543210 786543210 t601 (by decide +kernel)) (
    each (step 7 876543210 876543210 t602 (by decide +kernel)) (
    each (step 8 876543210 876543210 t603 (by decide +kernel)) (
    empty))))))))))
theorem t957 : Blocks (decode 8 22222210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t385 (by decide +kernel)) (
    each (step 1 765432810 287654310 t508 (by decide +kernel)) (
    each (step 2 876543210 876543210 t604 (by decide +kernel)) (
    each (step 3 876543210 876543210 t605 (by decide +kernel)) (
    each (step 4 876542310 876542310 t605 (by decide +kernel)) (
    each (step 5 876532410 876524310 t605 (by decide +kernel)) (
    each (step 6 876432510 876254310 t605 (by decide +kernel)) (
    each (step 7 875432610 872654310 t605 (by decide +kernel)) (
    each (step 8 865432710 827654310 t605 (by decide +kernel)) (
    empty))))))))))
theorem t958 : Blocks (decode 8 32222210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t386 (by decide +kernel)) (
    each (step 1 765432810 287654310 t510 (by decide +kernel)) (
    each (step 2 786543210 786543210 t605 (by decide +kernel)) (
    each (step 3 876543210 876543210 t606 (by decide +kernel)) (
    each (step 4 876543210 876543210 t607 (by decide +kernel)) (
    each (step 5 876534210 876534210 t607 (by decide +kernel)) (
    each (step 6 876435210 876354210 t607 (by decide +kernel)) (
    each (step 7 875436210 873654210 t607 (by decide +kernel)) (
    each (step 8 876543210 876543210 t608 (by decide +kernel)) (
    empty))))))))))
theorem t959 : Blocks (decode 8 33222210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t387 (by decide +kernel)) (
    each (step 1 765432810 287654310 t514 (by decide +kernel)) (
    each (step 2 768543210 687543210 t606 (by decide +kernel)) (
    each (step 3 876543210 876543210 t609 (by decide +kernel)) (
    each (step 4 876543210 876543210 t610 (by decide +kernel)) (
    each (step 5 876534210 876534210 t610 (by decide +kernel)) (
    each (step 6 876435210 876354210 t610 (by decide +kernel)) (
    each (step 7 876543210 876543210 t611 (by decide +kernel)) (
    each (step 8 867543210 867543210 t611 (by decide +kernel)) (
    empty))))))))))
theorem t960 : Blocks (decode 8 43222210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t388 (by decide +kernel)) (
    each (step 1 765432810 287654310 t515 (by decide +kernel)) (
    each (step 2 768543210 687543210 t607 (by decide +kernel)) (
    each (step 3 786543210 786543210 t610 (by decide +kernel)) (
    each (step 4 687542310 768542310 t610 (by decide +kernel)) (
    each (step 5 876543210 876543210 t612 (by decide +kernel)) (
    each (step 6 876453210 876453210 t612 (by decide +kernel)) (
    each (step 7 876543210 876543210 t613 (by decide +kernel)) (
    each (step 8 867542310 867542310 t613 (by decide +kernel)) (
    empty))))))))))
theorem t961 : Blocks (decode 8 73222210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t389 (by decide +kernel)) (
    each (step 1 765432810 287654310 t516 (by decide +kernel)) (
    each (step 2 768543210 687543210 t608 (by decide +kernel)) (
    each (step 3 786543210 786543210 t611 (by decide +kernel)) (
    each (step 4 786543210 786543210 t613 (by decide +kernel)) (
    each (step 5 786534210 786534210 t613 (by decide +kernel)) (
    each (step 6 786435210 786354210 t613 (by decide +kernel)) (
    each (step 7 876543210 876543210 t614 (by decide +kernel)) (
    each (step 8 876543210 876543210 t615 (by decide +kernel)) (
    empty))))))))))
theorem t962 : Blocks (decode 8 33322210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t390 (by decide +kernel)) (
    each (step 1 765432810 287654310 t523 (by decide +kernel)) (
    each (step 2 765843210 587643210 t609 (by decide +kernel)) (
    each (step 3 876543210 876543210 t616 (by decide +kernel)) (
    each (step 4 876543210 876543210 t617 (by decide +kernel)) (
    each (step 5 876534210 876534210 t617 (by decide +kernel)) (
    each (step 6 876543210 876543210 t618 (by decide +kernel)) (
    each (step 7 875643210 875643210 t618 (by decide +kernel)) (
    each (step 8 865743210 857643210 t618 (by decide +kernel)) (
    empty))))))))))
theorem t963 : Blocks (decode 8 43322210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t391 (by decide +kernel)) (
    each (step 1 765432810 287654310 t524 (by decide +kernel)) (
    each (step 2 765843210 587643210 t610 (by decide +kernel)) (
    each (step 3 786543210 786543210 t617 (by decide +kernel)) (
    each (step 4 876543210 876543210 t619 (by decide +kernel)) (
    each (step 5 876543210 876543210 t620 (by decide +kernel)) (
    each (step 6 876543210 876543210 t621 (by decide +kernel)) (
    each (step 7 875643210 875643210 t621 (by decide +kernel)) (
    each (step 8 865742310 857642310 t625 (by decide +kernel)) (
    empty))))))))))
theorem t964 : Blocks (decode 8 63322210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t392 (by decide +kernel)) (
    each (step 1 765432810 287654310 t525 (by decide +kernel)) (
    each (step 2 765843210 587643210 t611 (by decide +kernel)) (
    each (step 3 786543210 786543210 t618 (by decide +kernel)) (
    each (step 4 786543210 786543210 t621 (by decide +kernel)) (
    each (step 5 786534210 786534210 t621 (by decide +kernel)) (
    each (step 6 876543210 876543210 t622 (by decide +kernel)) (
    each (step 7 876543210 876543210 t623 (by decide +kernel)) (
    each (step 8 876543210 876543210 t624 (by decide +kernel)) (
    empty))))))))))
theorem t965 : Blocks (decode 8 54322210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t393 (by decide +kernel)) (
    each (step 1 765432810 287654310 t526 (by decide +kernel)) (
    each (step 2 765843210 587643210 t612 (by decide +kernel)) (
    each (step 3 768543210 687543210 t620 (by decide +kernel)) (
    each (step 4 758642310 685742310 t620 (by decide +kernel)) (
    each (step 5 658732410 658724310 t620 (by decide +kernel)) (
    each (step 6 876543210 876543210 t626 (by decide +kernel)) (
    each (step 7 875642310 875642310 t626 (by decide +kernel)) (
    each (step 8 865732410 857624310 t626 (by decide +kernel)) (
    empty))))))))))
theorem t966 : Blocks (decode 8 64322210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t394 (by decide +kernel)) (
    each (step 1 765432810 287654310 t527 (by decide +kernel)) (
    each (step 2 765843210 587643210 t613 (by decide +kernel)) (
    each (step 3 768543210 687543210 t621 (by decide +kernel)) (
    each (step 4 786543210 786543210 t625 (by decide +kernel)) (
    each (step 5 786543210 786543210 t626 (by decide +kernel)) (
    each (step 6 876543210 876543210 t627 (by decide +kernel)) (
    each (step 7 876543210 876543210 t628 (by decide +kernel)) (
    each (step 8 876543210 876543210 t629 (by decide +kernel)) (
    empty))))))))))
theorem t967 : Blocks (decode 8 66322210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t395 (by decide +kernel)) (
    each (step 1 765432810 287654310 t528 (by decide +kernel)) (
    each (step 2 765843210 587643210 t614 (by decide +kernel)) (
    each (step 3 768543210 687543210 t622 (by decide +kernel)) (
    each (step 4 768543210 687543210 t627 (by decide +kernel)) (
    each (step 5 768534210 687534210 t627 (by decide +kernel)) (
    each (step 6 876543210 876543210 t630 (by decide +kernel)) (
    each (step 7 876543210 876543210 t631 (by decide +kernel)) (
    each (step 8 867543210 867543210 t631 (by decide +kernel)) (
    empty))))))))))
theorem t968 : Blocks (decode 8 76322210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t396 (by decide +kernel)) (
    each (step 1 765432810 287654310 t529 (by decide +kernel)) (
    each (step 2 765843210 587643210 t615 (by decide +kernel)) (
    each (step 3 768543210 687543210 t624 (by decide +kernel)) (
    each (step 4 768543210 687543210 t629 (by decide +kernel)) (
    each (step 5 768534210 687534210 t629 (by decide +kernel)) (
    each (step 6 786543210 786543210 t631 (by decide +kernel)) (
    each (step 7 876543210 876543210 t632 (by decide +kernel)) (
    each (step 8 876543210 876543210 t633 (by decide +kernel)) (
    empty))))))))))
theorem t969 : Blocks (decode 8 33332210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t397 (by decide +kernel)) (
    each (step 1 765432810 287654310 t544 (by decide +kernel)) (
    each (step 2 765483210 487653210 t616 (by decide +kernel)) (
    each (step 3 876543210 876543210 t634 (by decide +kernel)) (
    each (step 4 876543210 876543210 t635 (by decide +kernel)) (
    each (step 5 876543210 876543210 t636 (by decide +kernel)) (
    each (step 6 876453210 876453210 t636 (by decide +kernel)) (
    each (step 7 875463210 874653210 t636 (by decide +kernel)) (
    each (step 8 865473210 847653210 t636 (by decide +kernel)) (
    empty))))))))))
theorem t970 : Blocks (decode 8 43332210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t398 (by decide +kernel)) (
    each (step 1 765432810 287654310 t545 (by decide +kernel)) (
    each (step 2 765483210 487653210 t617 (by decide +kernel)) (
    each (step 3 786543210 786543210 t635 (by decide +kernel)) (
    each (step 4 876543210 876543210 t637 (by decide +kernel)) (
    each (step 5 876543210 876543210 t638 (by decide +kernel)) (
    each (step 6 876453210 876453210 t638 (by decide +kernel)) (
    each (step 7 875463210 874653210 t638 (by decide +kernel)) (
    each (step 8 876543210 876543210 t639 (by decide +kernel)) (
    empty))))))))))
theorem t971 : Blocks (decode 8 53332210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t399 (by decide +kernel)) (
    each (step 1 765432810 287654310 t546 (by decide +kernel)) (
    each (step 2 765483210 487653210 t618 (by decide +kernel)) (
    each (step 3 786543210 786543210 t636 (by decide +kernel)) (
    each (step 4 786543210 786543210 t638 (by decide +kernel)) (
    each (step 5 876543210 876543210 t640 (by decide +kernel)) (
    each (step 6 876543210 876543210 t641 (by decide +kernel)) (
    each (step 7 875643210 875643210 t641 (by decide +kernel)) (
    each (step 8 876543210 876543210 t642 (by decide +kernel)) (
    empty))))))))))
theorem t972 : Blocks (decode 8 44332210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t400 (by decide +kernel)) (
    each (step 1 765432810 287654310 t547 (by decide +kernel)) (
    each (step 2 765483210 487653210 t619 (by decide +kernel)) (
    each (step 3 768543210 687543210 t637 (by decide +kernel)) (
    each (step 4 548762310 654872310 t637 (by decide +kernel)) (
    each (step 5 876543210 876543210 t643 (by decide +kernel)) (
    each (step 6 876453210 876453210 t643 (by decide +kernel)) (
    each (step 7 854762310 854762310 t643 (by decide +kernel)) (
    each (step 8 854672310 845762310 t643 (by decide +kernel)) (
    empty))))))))))
theorem t973 : Blocks (decode 8 54332210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t401 (by decide +kernel)) (
    each (step 1 765432810 287654310 t548 (by decide +kernel)) (
    each (step 2 765483210 487653210 t621 (by decide +kernel)) (
    each (step 3 768543210 687543210 t638 (by decide +kernel)) (
    each (step 4 786543210 786543210 t643 (by decide +kernel)) (
    each (step 5 876543210 876543210 t644 (by decide +kernel)) (
    each (step 6 876543210 876543210 t645 (by decide +kernel)) (
    each (step 7 876543210 876543210 t646 (by decide +kernel)) (
    each (step 8 876543210 876543210 t647 (by decide +kernel)) (
    empty))))))))))
theorem t974 : Blocks (decode 8 55332210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t402 (by decide +kernel)) (
    each (step 1 765432810 287654310 t549 (by decide +kernel)) (
    each (step 2 765483210 487653210 t622 (by decide +kernel)) (
    each (step 3 768543210 687543210 t640 (by decide +kernel)) (
    each (step 4 768543210 687543210 t644 (by decide +kernel)) (
    each (step 5 876543210 876543210 t648 (by decide +kernel)) (
    each (step 6 876543210 876543210 t649 (by decide +kernel)) (
    each (step 7 876543210 876543210 t650 (by decide +kernel)) (
    each (step 8 867543210 867543210 t650 (by decide +kernel)) (
    empty))))))))))
theorem t975 : Blocks (decode 8 65332210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t403 (by decide +kernel)) (
    each (step 1 765432810 287654310 t550 (by decide +kernel)) (
    each (step 2 765483210 487653210 t623 (by decide +kernel)) (
    each (step 3 768543210 687543210 t641 (by decide +kernel)) (
    each (step 4 768543210 687543210 t645 (by decide +kernel)) (
    each (step 5 786543210 786543210 t649 (by decide +kernel)) (
    each (step 6 687453210 768453210 t649 (by decide +kernel)) (
    each (step 7 876543210 876543210 t651 (by decide +kernel)) (
    each (step 8 867453210 867453210 t651 (by decide +kernel)) (
    empty))))))))))
theorem t976 : Blocks (decode 8 75332210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t404 (by decide +kernel)) (
    each (step 1 765432810 287654310 t551 (by decide +kernel)) (
    each (step 2 765483210 487653210 t624 (by decide +kernel)) (
    each (step 3 768543210 687543210 t642 (by decide +kernel)) (
    each (step 4 768543210 687543210 t647 (by decide +kernel)) (
    each (step 5 786543210 786543210 t650 (by decide +kernel)) (
    each (step 6 786543210 786543210 t651 (by decide +kernel)) (
    each (step 7 876543210 876543210 t652 (by decide +kernel)) (
    each (step 8 876543210 876543210 t653 (by decide +kernel)) (
    empty))))))))))
theorem t977 : Blocks (decode 8 54432210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t405 (by decide +kernel)) (
    each (step 1 765432810 287654310 t552 (by decide +kernel)) (
    each (step 2 765483210 487653210 t625 (by decide +kernel)) (
    each (step 3 765843210 587643210 t643 (by decide +kernel)) (
    each (step 4 748652310 685472310 t639 (by decide +kernel)) (
    each (step 5 876543210 876543210 t654 (by decide +kernel)) (
    each (step 6 784652310 785462310 t646 (by decide +kernel)) (
    each (step 7 784562310 784562310 t646 (by decide +kernel)) (
    each (step 8 876543210 876543210 t655 (by decide +kernel)) (
    empty))))))))))
theorem t978 : Blocks (decode 8 55432210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t406 (by decide +kernel)) (
    each (step 1 765432810 287654310 t553 (by decide +kernel)) (
    each (step 2 765483210 487653210 t627 (by decide +kernel)) (
    each (step 3 765843210 587643210 t644 (by decide +kernel)) (
    each (step 4 768543210 687543210 t654 (by decide +kernel)) (
    each (step 5 876543210 876543210 t656 (by decide +kernel)) (
    each (step 6 876543210 876543210 t657 (by decide +kernel)) (
    each (step 7 876543210 876543210 t658 (by decide +kernel)) (
    each (step 8 867543210 867543210 t658 (by decide +kernel)) (
    empty))))))))))
theorem t979 : Blocks (decode 8 65432210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t407 (by decide +kernel)) (
    each (step 1 765432810 287654310 t554 (by decide +kernel)) (
    each (step 2 765483210 487653210 t628 (by decide +kernel)) (
    each (step 3 765843210 587643210 t646 (by decide +kernel)) (
    each (step 4 674852310 578462310 t646 (by decide +kernel)) (
    each (step 5 786543210 786543210 t657 (by decide +kernel)) (
    each (step 6 687452310 768452310 t657 (by decide +kernel)) (
    each (step 7 876543210 876543210 t659 (by decide +kernel)) (
    each (step 8 867452310 867452310 t659 (by decide +kernel)) (
    empty))))))))))
theorem t980 : Blocks (decode 8 75432210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t408 (by decide +kernel)) (
    each (step 1 765432810 287654310 t555 (by decide +kernel)) (
    each (step 2 765483210 487653210 t629 (by decide +kernel)) (
    each (step 3 765843210 587643210 t647 (by decide +kernel)) (
    each (step 4 768543210 687543210 t655 (by decide +kernel)) (
    each (step 5 786543210 786543210 t658 (by decide +kernel)) (
    each (step 6 786543210 786543210 t659 (by decide +kernel)) (
    each (step 7 876543210 876543210 t660 (by decide +kernel)) (
    each (step 8 876543210 876543210 t661 (by decide +kernel)) (
    empty))))))))))
theorem t981 : Blocks (decode 8 55532210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t409 (by decide +kernel)) (
    each (step 1 765432810 287654310 t556 (by decide +kernel)) (
    each (step 2 765483210 487653210 t630 (by decide +kernel)) (
    each (step 3 765843210 587643210 t648 (by decide +kernel)) (
    each (step 4 765843210 587643210 t656 (by decide +kernel)) (
    each (step 5 876543210 876543210 t662 (by decide +kernel)) (
    each (step 6 876543210 876543210 t663 (by decide +kernel)) (
    each (step 7 875643210 875643210 t663 (by decide +kernel)) (
    each (step 8 865743210 857643210 t663 (by decide +kernel)) (
    empty))))))))))
theorem t982 : Blocks (decode 8 65532210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t410 (by decide +kernel)) (
    each (step 1 765432810 287654310 t557 (by decide +kernel)) (
    each (step 2 765483210 487653210 t631 (by decide +kernel)) (
    each (step 3 765843210 587643210 t650 (by decide +kernel)) (
    each (step 4 765843210 587643210 t658 (by decide +kernel)) (
    each (step 5 786543210 786543210 t663 (by decide +kernel)) (
    each (step 6 876543210 876543210 t664 (by decide +kernel)) (
    each (step 7 876543210 876543210 t665 (by decide +kernel)) (
    each (step 8 876543210 876543210 t666 (by decide +kernel)) (
    empty))))))))))
theorem t983 : Blocks (decode 8 66532210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t411 (by decide +kernel)) (
    each (step 1 765432810 287654310 t558 (by decide +kernel)) (
    each (step 2 765483210 487653210 t632 (by decide +kernel)) (
    each (step 3 765843210 587643210 t652 (by decide +kernel)) (
    each (step 4 765843210 587643210 t660 (by decide +kernel)) (
    each (step 5 768543210 687543210 t664 (by decide +kernel)) (
    each (step 6 876543210 876543210 t667 (by decide +kernel)) (
    each (step 7 876543210 876543210 t668 (by decide +kernel)) (
    each (step 8 867543210 867543210 t668 (by decide +kernel)) (
    empty))))))))))
theorem t984 : Blocks (decode 8 76532210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t412 (by decide +kernel)) (
    each (step 1 765432810 287654310 t559 (by decide +kernel)) (
    each (step 2 765483210 487653210 t633 (by decide +kernel)) (
    each (step 3 765843210 587643210 t653 (by decide +kernel)) (
    each (step 4 765843210 587643210 t661 (by decide +kernel)) (
    each (step 5 768543210 687543210 t666 (by decide +kernel)) (
    each (step 6 786543210 786543210 t668 (by decide +kernel)) (
    each (step 7 876543210 876543210 t669 (by decide +kernel)) (
    each (step 8 876543210 876543210 t670 (by decide +kernel)) (
    empty))))))))))
theorem t985 : Blocks (decode 8 33333210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t413 (by decide +kernel)) (
    each (step 1 765432810 287654310 t584 (by decide +kernel)) (
    each (step 2 765438210 387654210 t634 (by decide +kernel)) (
    each (step 3 876543210 876543210 t671 (by decide +kernel)) (
    each (step 4 876543210 876543210 t672 (by decide +kernel)) (
    each (step 5 876534210 876534210 t672 (by decide +kernel)) (
    each (step 6 876435210 876354210 t672 (by decide +kernel)) (
    each (step 7 875436210 873654210 t672 (by decide +kernel)) (
    each (step 8 865437210 837654210 t672 (by decide +kernel)) (
    empty))))))))))
theorem t986 : Blocks (decode 8 43333210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t414 (by decide +kernel)) (
    each (step 1 765432810 287654310 t585 (by decide +kernel)) (
    each (step 2 765438210 387654210 t636 (by decide +kernel)) (
    each (step 3 786543210 786543210 t672 (by decide +kernel)) (
    each (step 4 876543210 876543210 t673 (by decide +kernel)) (
    each (step 5 876543210 876543210 t674 (by decide +kernel)) (
    each (step 6 876453210 876453210 t674 (by decide +kernel)) (
    each (step 7 875463210 874653210 t674 (by decide +kernel)) (
    each (step 8 876543210 876543210 t675 (by decide +kernel)) (
    empty))))))))))
theorem t987 : Blocks (decode 8 44333210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t415 (by decide +kernel)) (
    each (step 1 765432810 287654310 t586 (by decide +kernel)) (
    each (step 2 765438210 387654210 t640 (by decide +kernel)) (
    each (step 3 768543210 687543210 t673 (by decide +kernel)) (
    each (step 4 876543210 876543210 t676 (by decide +kernel)) (
    each (step 5 876543210 876543210 t677 (by decide +kernel)) (
    each (step 6 876453210 876453210 t677 (by decide +kernel)) (
    each (step 7 876543210 876543210 t678 (by decide +kernel)) (
    each (step 8 867543210 867543210 t678 (by decide +kernel)) (
    empty))))))))))
theorem t988 : Blocks (decode 8 54333210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t416 (by decide +kernel)) (
    each (step 1 765432810 287654310 t587 (by decide +kernel)) (
    each (step 2 765438210 387654210 t641 (by decide +kernel)) (
    each (step 3 768543210 687543210 t674 (by decide +kernel)) (
    each (step 4 786543210 786543210 t677 (by decide +kernel)) (
    each (step 5 687534210 768534210 t677 (by decide +kernel)) (
    each (step 6 876543210 876543210 t679 (by decide +kernel)) (
    each (step 7 876543210 876543210 t680 (by decide +kernel)) (
    each (step 8 867534210 867534210 t680 (by decide +kernel)) (
    empty))))))))))
theorem t989 : Blocks (decode 8 74333210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t417 (by decide +kernel)) (
    each (step 1 765432810 287654310 t588 (by decide +kernel)) (
    each (step 2 765438210 387654210 t642 (by decide +kernel)) (
    each (step 3 768543210 687543210 t675 (by decide +kernel)) (
    each (step 4 786543210 786543210 t678 (by decide +kernel)) (
    each (step 5 786543210 786543210 t680 (by decide +kernel)) (
    each (step 6 786453210 786453210 t680 (by decide +kernel)) (
    each (step 7 876543210 876543210 t681 (by decide +kernel)) (
    each (step 8 876543210 876543210 t682 (by decide +kernel)) (
    empty))))))))))
theorem t990 : Blocks (decode 8 44433210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t418 (by decide +kernel)) (
    each (step 1 765432810 287654310 t589 (by decide +kernel)) (
    each (step 2 765438210 387654210 t648 (by decide +kernel)) (
    each (step 3 765843210 587643210 t676 (by decide +kernel)) (
    each (step 4 876543210 876543210 t683 (by decide +kernel)) (
    each (step 5 876543210 876543210 t684 (by decide +kernel)) (
    each (step 6 876543210 876543210 t685 (by decide +kernel)) (
    each (step 7 875643210 875643210 t685 (by decide +kernel)) (
    each (step 8 865743210 857643210 t685 (by decide +kernel)) (
    empty))))))))))
theorem t991 : Blocks (decode 8 54433210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t419 (by decide +kernel)) (
    each (step 1 765432810 287654310 t590 (by decide +kernel)) (
    each (step 2 765438210 387654210 t649 (by decide +kernel)) (
    each (step 3 765843210 587643210 t677 (by decide +kernel)) (
    each (step 4 786543210 786543210 t684 (by decide +kernel)) (
    each (step 5 876543210 876543210 t686 (by decide +kernel)) (
    each (step 6 876543210 876543210 t687 (by decide +kernel)) (
    each (step 7 875643210 875643210 t687 (by decide +kernel)) (
    each (step 8 865734210 857634210 t691 (by decide +kernel)) (
    empty))))))))))
theorem t992 : Blocks (decode 8 64433210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t420 (by decide +kernel)) (
    each (step 1 765432810 287654310 t591 (by decide +kernel)) (
    each (step 2 765438210 387654210 t650 (by decide +kernel)) (
    each (step 3 765843210 587643210 t678 (by decide +kernel)) (
    each (step 4 786543210 786543210 t685 (by decide +kernel)) (
    each (step 5 786543210 786543210 t687 (by decide +kernel)) (
    each (step 6 876543210 876543210 t688 (by decide +kernel)) (
    each (step 7 876543210 876543210 t689 (by decide +kernel)) (
    each (step 8 876543210 876543210 t690 (by decide +kernel)) (
    empty))))))))))
theorem t993 : Blocks (decode 8 65433210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t421 (by decide +kernel)) (
    each (step 1 765432810 287654310 t592 (by decide +kernel)) (
    each (step 2 765438210 387654210 t651 (by decide +kernel)) (
    each (step 3 765843210 587643210 t680 (by decide +kernel)) (
    each (step 4 768543210 687543210 t687 (by decide +kernel)) (
    each (step 5 786543210 786543210 t691 (by decide +kernel)) (
    each (step 6 876543210 876543210 t692 (by decide +kernel)) (
    each (step 7 876543210 876543210 t693 (by decide +kernel)) (
    each (step 8 876543210 876543210 t694 (by decide +kernel)) (
    empty))))))))))
theorem t994 : Blocks (decode 8 66433210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t422 (by decide +kernel)) (
    each (step 1 765432810 287654310 t593 (by decide +kernel)) (
    each (step 2 765438210 387654210 t652 (by decide +kernel)) (
    each (step 3 765843210 587643210 t681 (by decide +kernel)) (
    each (step 4 768543210 687543210 t688 (by decide +kernel)) (
    each (step 5 768543210 687543210 t692 (by decide +kernel)) (
    each (step 6 876543210 876543210 t695 (by decide +kernel)) (
    each (step 7 876543210 876543210 t696 (by decide +kernel)) (
    each (step 8 867543210 867543210 t696 (by decide +kernel)) (
    empty))))))))))
theorem t995 : Blocks (decode 8 76433210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t423 (by decide +kernel)) (
    each (step 1 765432810 287654310 t594 (by decide +kernel)) (
    each (step 2 765438210 387654210 t653 (by decide +kernel)) (
    each (step 3 765843210 587643210 t682 (by decide +kernel)) (
    each (step 4 768543210 687543210 t690 (by decide +kernel)) (
    each (step 5 768543210 687543210 t694 (by decide +kernel)) (
    each (step 6 786543210 786543210 t696 (by decide +kernel)) (
    each (step 7 876543210 876543210 t697 (by decide +kernel)) (
    each (step 8 876543210 876543210 t698 (by decide +kernel)) (
    empty))))))))))
theorem t996 : Blocks (decode 8 44443210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t424 (by decide +kernel)) (
    each (step 1 765432810 287654310 t595 (by decide +kernel)) (
    each (step 2 765438210 387654210 t662 (by decide +kernel)) (
    each (step 3 765483210 487653210 t683 (by decide +kernel)) (
    each (step 4 876543210 876543210 t699 (by decide +kernel)) (
    each (step 5 876543210 876543210 t700 (by decide +kernel)) (
    each (step 6 876453210 876453210 t700 (by decide +kernel)) (
    each (step 7 875463210 874653210 t700 (by decide +kernel)) (
    each (step 8 865473210 847653210 t700 (by decide +kernel)) (
    empty))))))))))
theorem t997 : Blocks (decode 8 54443210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t425 (by decide +kernel)) (
    each (step 1 765432810 287654310 t596 (by decide +kernel)) (
    each (step 2 765438210 387654210 t663 (by decide +kernel)) (
    each (step 3 765483210 487653210 t685 (by decide +kernel)) (
    each (step 4 786543210 786543210 t700 (by decide +kernel)) (
    each (step 5 876543210 876543210 t701 (by decide +kernel)) (
    each (step 6 876543210 876543210 t702 (by decide +kernel)) (
    each (step 7 875643210 875643210 t702 (by decide +kernel)) (
    each (step 8 876543210 876543210 t703 (by decide +kernel)) (
    empty))))))))))
theorem t998 : Blocks (decode 8 55443210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t426 (by decide +kernel)) (
    each (step 1 765432810 287654310 t597 (by decide +kernel)) (
    each (step 2 765438210 387654210 t664 (by decide +kernel)) (
    each (step 3 765483210 487653210 t688 (by decide +kernel)) (
    each (step 4 768543210 687543210 t701 (by decide +kernel)) (
    each (step 5 876543210 876543210 t704 (by decide +kernel)) (
    each (step 6 876543210 876543210 t705 (by decide +kernel)) (
    each (step 7 876543210 876543210 t706 (by decide +kernel)) (
    each (step 8 867543210 867543210 t706 (by decide +kernel)) (
    empty))))))))))
theorem t999 : Blocks (decode 8 65443210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t427 (by decide +kernel)) (
    each (step 1 765432810 287654310 t598 (by decide +kernel)) (
    each (step 2 765438210 387654210 t665 (by decide +kernel)) (
    each (step 3 765483210 487653210 t689 (by decide +kernel)) (
    each (step 4 768543210 687543210 t702 (by decide +kernel)) (
    each (step 5 786543210 786543210 t705 (by decide +kernel)) (
    each (step 6 687453210 768453210 t705 (by decide +kernel)) (
    each (step 7 876543210 876543210 t707 (by decide +kernel)) (
    each (step 8 867453210 867453210 t707 (by decide +kernel)) (
    empty))))))))))
theorem t1000 : Blocks (decode 8 75443210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t428 (by decide +kernel)) (
    each (step 1 765432810 287654310 t599 (by decide +kernel)) (
    each (step 2 765438210 387654210 t666 (by decide +kernel)) (
    each (step 3 765483210 487653210 t690 (by decide +kernel)) (
    each (step 4 768543210 687543210 t703 (by decide +kernel)) (
    each (step 5 786543210 786543210 t706 (by decide +kernel)) (
    each (step 6 786543210 786543210 t707 (by decide +kernel)) (
    each (step 7 876543210 876543210 t708 (by decide +kernel)) (
    each (step 8 876543210 876543210 t709 (by decide +kernel)) (
    empty))))))))))
theorem t1001 : Blocks (decode 8 55543210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t429 (by decide +kernel)) (
    each (step 1 765432810 287654310 t600 (by decide +kernel)) (
    each (step 2 765438210 387654210 t667 (by decide +kernel)) (
    each (step 3 765483210 487653210 t695 (by decide +kernel)) (
    each (step 4 765843210 587643210 t704 (by decide +kernel)) (
    each (step 5 876543210 876543210 t710 (by decide +kernel)) (
    each (step 6 876543210 876543210 t711 (by decide +kernel)) (
    each (step 7 875643210 875643210 t711 (by decide +kernel)) (
    each (step 8 865743210 857643210 t711 (by decide +kernel)) (
    empty))))))))))
theorem t1002 : Blocks (decode 8 65543210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t430 (by decide +kernel)) (
    each (step 1 765432810 287654310 t601 (by decide +kernel)) (
    each (step 2 765438210 387654210 t668 (by decide +kernel)) (
    each (step 3 765483210 487653210 t696 (by decide +kernel)) (
    each (step 4 765843210 587643210 t706 (by decide +kernel)) (
    each (step 5 786543210 786543210 t711 (by decide +kernel)) (
    each (step 6 876543210 876543210 t712 (by decide +kernel)) (
    each (step 7 876543210 876543210 t713 (by decide +kernel)) (
    each (step 8 876543210 876543210 t714 (by decide +kernel)) (
    empty))))))))))
theorem t1003 : Blocks (decode 8 66543210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t431 (by decide +kernel)) (
    each (step 1 765432810 287654310 t602 (by decide +kernel)) (
    each (step 2 765438210 387654210 t669 (by decide +kernel)) (
    each (step 3 765483210 487653210 t697 (by decide +kernel)) (
    each (step 4 765843210 587643210 t708 (by decide +kernel)) (
    each (step 5 768543210 687543210 t712 (by decide +kernel)) (
    each (step 6 876543210 876543210 t715 (by decide +kernel)) (
    each (step 7 876543210 876543210 t716 (by decide +kernel)) (
    each (step 8 867543210 867543210 t716 (by decide +kernel)) (
    empty))))))))))
theorem t1004 : Blocks (decode 8 76543210) :=
  grow _ (by decide) (
    each (step 0 765432180 187654320 t432 (by decide +kernel)) (
    each (step 1 765432810 287654310 t603 (by decide +kernel)) (
    each (step 2 765438210 387654210 t670 (by decide +kernel)) (
    each (step 3 765483210 487653210 t698 (by decide +kernel)) (
    each (step 4 765843210 587643210 t709 (by decide +kernel)) (
    each (step 5 768543210 687543210 t714 (by decide +kernel)) (
    each (step 6 786543210 786543210 t716 (by decide +kernel)) (
    each (step 7 876543210 876543210 t717 (by decide +kernel)) (
    each (step 8 876543210 876543210 t718 (by decide +kernel)) (
    empty))))))))))
theorem t1005 : Blocks (decode 7 0) :=
  grow _ (by decide) (
    each (step 0 76543210 76543210 t719 (by decide +kernel)) (
    each (step 1 76543210 76543210 t720 (by decide +kernel)) (
    each (step 2 76543201 76543201 t720 (by decide +kernel)) (
    each (step 3 76543102 76543021 t720 (by decide +kernel)) (
    each (step 4 76542103 76540321 t720 (by decide +kernel)) (
    each (step 5 76532104 76504321 t720 (by decide +kernel)) (
    each (step 6 76432105 76054321 t720 (by decide +kernel)) (
    each (step 7 75432106 70654321 t720 (by decide +kernel)) (
    empty)))))))))
theorem t1006 : Blocks (decode 7 1000000) :=
  grow _ (by decide) (
    each (step 0 67543210 67543210 t720 (by decide +kernel)) (
    each (step 1 76543210 76543210 t721 (by decide +kernel)) (
    each (step 2 76543210 76543210 t722 (by decide +kernel)) (
    each (step 3 76543120 76543120 t722 (by decide +kernel)) (
    each (step 4 76542130 76541320 t722 (by decide +kernel)) (
    each (step 5 76532140 76514320 t722 (by decide +kernel)) (
    each (step 6 76432150 76154320 t722 (by decide +kernel)) (
    each (step 7 76543210 76543210 t723 (by decide +kernel)) (
    empty)))))))))
theorem t1007 : Blocks (decode 7 1100000) :=
  grow _ (by decide) (
    each (step 0 65743210 57643210 t721 (by decide +kernel)) (
    each (step 1 76543210 76543210 t724 (by decide +kernel)) (
    each (step 2 76543210 76543210 t725 (by decide +kernel)) (
    each (step 3 76543120 76543120 t725 (by decide +kernel)) (
    each (step 4 76542130 76541320 t725 (by decide +kernel)) (
    each (step 5 76532140 76514320 t725 (by decide +kernel)) (
    each (step 6 76543210 76543210 t726 (by decide +kernel)) (
    each (step 7 75643210 75643210 t726 (by decide +kernel)) (
    empty)))))))))
theorem t1008 : Blocks (decode 7 2100000) :=
  grow _ (by decide) (
    each (step 0 65743210 57643210 t722 (by decide +kernel)) (
    each (step 1 67543210 67543210 t725 (by decide +kernel)) (
    each (step 2 57643201 65743201 t725 (by decide +kernel)) (
    each (step 3 76543210 76543210 t727 (by decide +kernel)) (
    each (step 4 76542310 76542310 t727 (by decide +kernel)) (
    each (step 5 76532410 76524310 t727 (by decide +kernel)) (
    each (step 6 76543210 76543210 t728 (by decide +kernel)) (
    each (step 7 75643201 75643201 t728 (by decide +kernel)) (
    empty)))))))))
theorem t1009 : Blocks (decode 7 6100000) :=
  grow _ (by decide) (
    each (step 0 65743210 57643210 t723 (by decide +kernel)) (
    each (step 1 67543210 67543210 t726 (by decide +kernel)) (
    each (step 2 67543210 67543210 t728 (by decide +kernel)) (
    each (step 3 67543120 67543120 t728 (by decide +kernel)) (
    each (step 4 67542130 67541320 t728 (by decide +kernel)) (
    each (step 5 67532140 67514320 t728 (by decide +kernel)) (
    each (step 6 76543210 76543210 t729 (by decide +kernel)) (
    each (step 7 76543210 76543210 t730 (by decide +kernel)) (
    empty)))))))))
theorem t1010 : Blocks (decode 7 1110000) :=
  grow _ (by decide) (
    each (step 0 65473210 47653210 t724 (by decide +kernel)) (
    each (step 1 76543210 76543210 t731 (by decide +kernel)) (
    each (step 2 76543210 76543210 t732 (by decide +kernel)) (
    each (step 3 76543120 76543120 t732 (by decide +kernel)) (
    each (step 4 76542130 76541320 t732 (by decide +kernel)) (
    each (step 5 76543210 76543210 t733 (by decide +kernel)) (
    each (step 6 76453210 76453210 t733 (by decide +kernel)) (
    each (step 7 75463210 74653210 t733 (by decide +kernel)) (
    empty)))))))))
theorem t1011 : Blocks (decode 7 2110000) :=
  grow _ (by decide) (
    each (step 0 65473210 47653210 t725 (by decide +kernel)) (
    each (step 1 67543210 67543210 t732 (by decide +kernel)) (
    each (step 2 76543210 76543210 t734 (by decide +kernel)) (
    each (step 3 76543210 76543210 t735 (by decide +kernel)) (
    each (step 4 76542310 76542310 t735 (by decide +kernel)) (
    each (step 5 76543210 76543210 t736 (by decide +kernel)) (
    each (step 6 76453210 76453210 t736 (by decide +kernel)) (
    each (step 7 75463201 74653201 t740 (by decide +kernel)) (
    empty)))))))))
theorem t1012 : Blocks (decode 7 5110000) :=
  grow _ (by decide) (
    each (step 0 65473210 47653210 t726 (by decide +kernel)) (
    each (step 1 67543210 67543210 t733 (by decide +kernel)) (
    each (step 2 67543210 67543210 t736 (by decide +kernel)) (
    each (step 3 67543120 67543120 t736 (by decide +kernel)) (
    each (step 4 67542130 67541320 t736 (by decide +kernel)) (
    each (step 5 76543210 76543210 t737 (by decide +kernel)) (
    each (step 6 76543210 76543210 t738 (by decide +kernel)) (
    each (step 7 76543210 76543210 t739 (by decide +kernel)) (
    empty)))))))))
theorem t1013 : Blocks (decode 7 3210000) :=
  grow _ (by decide) (
    each (step 0 65473210 47653210 t727 (by decide +kernel)) (
    each (step 1 65743210 57643210 t735 (by decide +kernel)) (
    each (step 2 64753201 57463201 t735 (by decide +kernel)) (
    each (step 3 54763102 54763021 t735 (by decide +kernel)) (
    each (step 4 76543210 76543210 t741 (by decide +kernel)) (
    each (step 5 76543210 76543210 t742 (by decide +kernel)) (
    each (step 6 76453201 76453201 t742 (by decide +kernel)) (
    each (step 7 75463102 74653021 t742 (by decide +kernel)) (
    empty)))))))))
theorem t1014 : Blocks (decode 7 5210000) :=
  grow _ (by decide) (
    each (step 0 65473210 47653210 t728 (by decide +kernel)) (
    each (step 1 65743210 57643210 t736 (by decide +kernel)) (
    each (step 2 67543210 67543210 t740 (by decide +kernel)) (
    each (step 3 67543210 67543210 t742 (by decide +kernel)) (
    each (step 4 67542310 67542310 t742 (by decide +kernel)) (
    each (step 5 76543210 76543210 t743 (by decide +kernel)) (
    each (step 6 76543210 76543210 t744 (by decide +kernel)) (
    each (step 7 76543210 76543210 t745 (by decide +kernel)) (
    empty)))))))))
theorem t1015 : Blocks (decode 7 5510000) :=
  grow _ (by decide) (
    each (step 0 65473210 47653210 t729 (by decide +kernel)) (
    each (step 1 65743210 57643210 t737 (by decide +kernel)) (
    each (step 2 65743210 57643210 t743 (by decide +kernel)) (
    each (step 3 65743120 57643120 t743 (by decide +kernel)) (
    each (step 4 65742130 57641320 t743 (by decide +kernel)) (
    each (step 5 76543210 76543210 t746 (by decide +kernel)) (
    each (step 6 76543210 76543210 t747 (by decide +kernel)) (
    each (step 7 75643210 75643210 t747 (by decide +kernel)) (
    empty)))))))))
theorem t1016 : Blocks (decode 7 6510000) :=
  grow _ (by decide) (
    each (step 0 65473210 47653210 t730 (by decide +kernel)) (
    each (step 1 65743210 57643210 t739 (by decide +kernel)) (
    each (step 2 65743210 57643210 t745 (by decide +kernel)) (
    each (step 3 65743120 57643120 t745 (by decide +kernel)) (
    each (step 4 65742130 57641320 t745 (by decide +kernel)) (
    each (step 5 67543210 67543210 t747 (by decide +kernel)) (
    each (step 6 76543210 76543210 t748 (by decide +kernel)) (
    each (step 7 76543210 76543210 t749 (by decide +kernel)) (
    empty)))))))))
theorem t1017 : Blocks (decode 7 1111000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t731 (by decide +kernel)) (
    each (step 1 76543210 76543210 t750 (by decide +kernel)) (
    each (step 2 76543210 76543210 t751 (by decide +kernel)) (
    each (step 3 76543120 76543120 t751 (by decide +kernel)) (
    each (step 4 76543210 76543210 t752 (by decide +kernel)) (
    each (step 5 76534210 76534210 t752 (by decide +kernel)) (
    each (step 6 76435210 76354210 t752 (by decide +kernel)) (
    each (step 7 75436210 73654210 t752 (by decide +kernel)) (
    empty)))))))))
theorem t1018 : Blocks (decode 7 2111000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t732 (by decide +kernel)) (
    each (step 1 67543210 67543210 t751 (by decide +kernel)) (
    each (step 2 76543210 76543210 t753 (by decide +kernel)) (
    each (step 3 76543210 76543210 t754 (by decide +kernel)) (
    each (step 4 76543210 76543210 t755 (by decide +kernel)) (
    each (step 5 76534210 76534210 t755 (by decide +kernel)) (
    each (step 6 76435210 76354210 t755 (by decide +kernel)) (
    each (step 7 76543210 76543210 t756 (by decide +kernel)) (
    empty)))))))))
theorem t1019 : Blocks (decode 7 4111000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t733 (by decide +kernel)) (
    each (step 1 67543210 67543210 t752 (by decide +kernel)) (
    each (step 2 67543210 67543210 t755 (by decide +kernel)) (
    each (step 3 67543120 67543120 t755 (by decide +kernel)) (
    each (step 4 76543210 76543210 t757 (by decide +kernel)) (
    each (step 5 76543210 76543210 t758 (by decide +kernel)) (
    each (step 6 76453210 76453210 t758 (by decide +kernel)) (
    each (step 7 76543210 76543210 t759 (by decide +kernel)) (
    empty)))))))))
theorem t1020 : Blocks (decode 7 2211000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t734 (by decide +kernel)) (
    each (step 1 65743210 57643210 t753 (by decide +kernel)) (
    each (step 2 43765201 54376201 t753 (by decide +kernel)) (
    each (step 3 76543210 76543210 t760 (by decide +kernel)) (
    each (step 4 76543210 76543210 t761 (by decide +kernel)) (
    each (step 5 76534210 76534210 t761 (by decide +kernel)) (
    each (step 6 74365201 74365201 t761 (by decide +kernel)) (
    each (step 7 74356201 73465201 t761 (by decide +kernel)) (
    empty)))))))))
theorem t1021 : Blocks (decode 7 3211000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t735 (by decide +kernel)) (
    each (step 1 65743210 57643210 t754 (by decide +kernel)) (
    each (step 2 67543210 67543210 t760 (by decide +kernel)) (
    each (step 3 57643120 65743120 t760 (by decide +kernel)) (
    each (step 4 76543210 76543210 t762 (by decide +kernel)) (
    each (step 5 76534210 76534210 t762 (by decide +kernel)) (
    each (step 6 76435201 76354201 t773 (by decide +kernel)) (
    each (step 7 75436102 73654021 t773 (by decide +kernel)) (
    empty)))))))))
theorem t1022 : Blocks (decode 7 4211000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t736 (by decide +kernel)) (
    each (step 1 65743210 57643210 t755 (by decide +kernel)) (
    each (step 2 67543210 67543210 t761 (by decide +kernel)) (
    each (step 3 67543210 67543210 t762 (by decide +kernel)) (
    each (step 4 76543210 76543210 t763 (by decide +kernel)) (
    each (step 5 76543210 76543210 t764 (by decide +kernel)) (
    each (step 6 76543210 76543210 t765 (by decide +kernel)) (
    each (step 7 76543210 76543210 t766 (by decide +kernel)) (
    empty)))))))))
theorem t1023 : Blocks (decode 7 4411000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t737 (by decide +kernel)) (
    each (step 1 65743210 57643210 t757 (by decide +kernel)) (
    each (step 2 65743210 57643210 t763 (by decide +kernel)) (
    each (step 3 65743120 57643120 t763 (by decide +kernel)) (
    each (step 4 76543210 76543210 t767 (by decide +kernel)) (
    each (step 5 76543210 76543210 t768 (by decide +kernel)) (
    each (step 6 76543210 76543210 t769 (by decide +kernel)) (
    each (step 7 75643210 75643210 t769 (by decide +kernel)) (
    empty)))))))))
theorem t1024 : Blocks (decode 7 5411000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t738 (by decide +kernel)) (
    each (step 1 65743210 57643210 t758 (by decide +kernel)) (
    each (step 2 65743210 57643210 t764 (by decide +kernel)) (
    each (step 3 65743120 57643120 t764 (by decide +kernel)) (
    each (step 4 67543210 67543210 t768 (by decide +kernel)) (
    each (step 5 57634210 65734210 t768 (by decide +kernel)) (
    each (step 6 76543210 76543210 t770 (by decide +kernel)) (
    each (step 7 75634210 75634210 t770 (by decide +kernel)) (
    empty)))))))))
theorem t1025 : Blocks (decode 7 6411000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t739 (by decide +kernel)) (
    each (step 1 65743210 57643210 t759 (by decide +kernel)) (
    each (step 2 65743210 57643210 t766 (by decide +kernel)) (
    each (step 3 65743120 57643120 t766 (by decide +kernel)) (
    each (step 4 67543210 67543210 t769 (by decide +kernel)) (
    each (step 5 67543210 67543210 t770 (by decide +kernel)) (
    each (step 6 76543210 76543210 t771 (by decide +kernel)) (
    each (step 7 76543210 76543210 t772 (by decide +kernel)) (
    empty)))))))))
theorem t1026 : Blocks (decode 7 4221000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t740 (by decide +kernel)) (
    each (step 1 65473210 47653210 t761 (by decide +kernel)) (
    each (step 2 63754201 57436201 t756 (by decide +kernel)) (
    each (step 3 67543210 67543210 t773 (by decide +kernel)) (
    each (step 4 76543210 76543210 t774 (by decide +kernel)) (
    each (step 5 67354201 67435201 t765 (by decide +kernel)) (
    each (step 6 67345201 67345201 t765 (by decide +kernel)) (
    each (step 7 76543210 76543210 t775 (by decide +kernel)) (
    empty)))))))))
theorem t1027 : Blocks (decode 7 4321000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t742 (by decide +kernel)) (
    each (step 1 65473210 47653210 t762 (by decide +kernel)) (
    each (step 2 65743210 57643210 t773 (by decide +kernel)) (
    each (step 3 64753120 57463120 t773 (by decide +kernel)) (
    each (step 4 76543210 76543210 t776 (by decide +kernel)) (
    each (step 5 76543210 76543210 t777 (by decide +kernel)) (
    each (step 6 76453120 76453120 t777 (by decide +kernel)) (
    each (step 7 76543210 76543210 t778 (by decide +kernel)) (
    empty)))))))))
theorem t1028 : Blocks (decode 7 4421000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t743 (by decide +kernel)) (
    each (step 1 65473210 47653210 t763 (by decide +kernel)) (
    each (step 2 65743210 57643210 t774 (by decide +kernel)) (
    each (step 3 65743210 57643210 t776 (by decide +kernel)) (
    each (step 4 76543210 76543210 t779 (by decide +kernel)) (
    each (step 5 76543210 76543210 t780 (by decide +kernel)) (
    each (step 6 76543210 76543210 t781 (by decide +kernel)) (
    each (step 7 75643210 75643210 t781 (by decide +kernel)) (
    empty)))))))))
theorem t1029 : Blocks (decode 7 5421000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t744 (by decide +kernel)) (
    each (step 1 65473210 47653210 t765 (by decide +kernel)) (
    each (step 2 56374201 46735201 t765 (by decide +kernel)) (
    each (step 3 65743210 57643210 t777 (by decide +kernel)) (
    each (step 4 67543210 67543210 t780 (by decide +kernel)) (
    each (step 5 57634201 65734201 t780 (by decide +kernel)) (
    each (step 6 76543210 76543210 t782 (by decide +kernel)) (
    each (step 7 75634201 75634201 t782 (by decide +kernel)) (
    empty)))))))))
theorem t1030 : Blocks (decode 7 6421000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t745 (by decide +kernel)) (
    each (step 1 65473210 47653210 t766 (by decide +kernel)) (
    each (step 2 65743210 57643210 t775 (by decide +kernel)) (
    each (step 3 65743210 57643210 t778 (by decide +kernel)) (
    each (step 4 67543210 67543210 t781 (by decide +kernel)) (
    each (step 5 67543210 67543210 t782 (by decide +kernel)) (
    each (step 6 76543210 76543210 t783 (by decide +kernel)) (
    each (step 7 76543210 76543210 t784 (by decide +kernel)) (
    empty)))))))))
theorem t1031 : Blocks (decode 7 4441000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t746 (by decide +kernel)) (
    each (step 1 65473210 47653210 t767 (by decide +kernel)) (
    each (step 2 65473210 47653210 t779 (by decide +kernel)) (
    each (step 3 65473120 47653120 t779 (by decide +kernel)) (
    each (step 4 76543210 76543210 t785 (by decide +kernel)) (
    each (step 5 76543210 76543210 t786 (by decide +kernel)) (
    each (step 6 76453210 76453210 t786 (by decide +kernel)) (
    each (step 7 75463210 74653210 t786 (by decide +kernel)) (
    empty)))))))))
theorem t1032 : Blocks (decode 7 5441000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t747 (by decide +kernel)) (
    each (step 1 65473210 47653210 t769 (by decide +kernel)) (
    each (step 2 65473210 47653210 t781 (by decide +kernel)) (
    each (step 3 65473120 47653120 t781 (by decide +kernel)) (
    each (step 4 67543210 67543210 t786 (by decide +kernel)) (
    each (step 5 76543210 76543210 t787 (by decide +kernel)) (
    each (step 6 76543210 76543210 t788 (by decide +kernel)) (
    each (step 7 76543210 76543210 t789 (by decide +kernel)) (
    empty)))))))))
theorem t1033 : Blocks (decode 7 5541000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t748 (by decide +kernel)) (
    each (step 1 65473210 47653210 t771 (by decide +kernel)) (
    each (step 2 65473210 47653210 t783 (by decide +kernel)) (
    each (step 3 65473120 47653120 t783 (by decide +kernel)) (
    each (step 4 65743210 57643210 t787 (by decide +kernel)) (
    each (step 5 76543210 76543210 t790 (by decide +kernel)) (
    each (step 6 76543210 76543210 t791 (by decide +kernel)) (
    each (step 7 75643210 75643210 t791 (by decide +kernel)) (
    empty)))))))))
theorem t1034 : Blocks (decode 7 6541000) :=
  grow _ (by decide) (
    each (step 0 65437210 37654210 t749 (by decide +kernel)) (
    each (step 1 65473210 47653210 t772 (by decide +kernel)) (
    each (step 2 65473210 47653210 t784 (by decide +kernel)) (
    each (step 3 65473120 47653120 t784 (by decide +kernel)) (
    each (step 4 65743210 57643210 t789 (by decide +kernel)) (
    each (step 5 67543210 67543210 t791 (by decide +kernel)) (
    each (step 6 76543210 76543210 t792 (by decide +kernel)) (
    each (step 7 76543210 76543210 t793 (by decide +kernel)) (
    empty)))))))))
theorem t1035 : Blocks (decode 7 1111100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t750 (by decide +kernel)) (
    each (step 1 76543210 76543210 t794 (by decide +kernel)) (
    each (step 2 76543210 76543210 t795 (by decide +kernel)) (
    each (step 3 76543210 76543210 t796 (by decide +kernel)) (
    each (step 4 76542310 76542310 t796 (by decide +kernel)) (
    each (step 5 76532410 76524310 t796 (by decide +kernel)) (
    each (step 6 76432510 76254310 t796 (by decide +kernel)) (
    each (step 7 75432610 72654310 t796 (by decide +kernel)) (
    empty)))))))))
theorem t1036 : Blocks (decode 7 2111100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t751 (by decide +kernel)) (
    each (step 1 67543210 67543210 t795 (by decide +kernel)) (
    each (step 2 76543210 76543210 t797 (by decide +kernel)) (
    each (step 3 76543210 76543210 t798 (by decide +kernel)) (
    each (step 4 76542310 76542310 t798 (by decide +kernel)) (
    each (step 5 76532410 76524310 t798 (by decide +kernel)) (
    each (step 6 76432510 76254310 t798 (by decide +kernel)) (
    each (step 7 76543210 76543210 t799 (by decide +kernel)) (
    empty)))))))))
theorem t1037 : Blocks (decode 7 3111100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t752 (by decide +kernel)) (
    each (step 1 67543210 67543210 t796 (by decide +kernel)) (
    each (step 2 67543210 67543210 t798 (by decide +kernel)) (
    each (step 3 76543210 76543210 t800 (by decide +kernel)) (
    each (step 4 76543210 76543210 t801 (by decide +kernel)) (
    each (step 5 76534210 76534210 t801 (by decide +kernel)) (
    each (step 6 76435210 76354210 t801 (by decide +kernel)) (
    each (step 7 76543210 76543210 t802 (by decide +kernel)) (
    empty)))))))))
theorem t1038 : Blocks (decode 7 2211100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t753 (by decide +kernel)) (
    each (step 1 65743210 57643210 t797 (by decide +kernel)) (
    each (step 2 76543210 76543210 t803 (by decide +kernel)) (
    each (step 3 76543210 76543210 t804 (by decide +kernel)) (
    each (step 4 76542310 76542310 t804 (by decide +kernel)) (
    each (step 5 76532410 76524310 t804 (by decide +kernel)) (
    each (step 6 74326501 73265401 t816 (by decide +kernel)) (
    each (step 7 74325601 72365401 t816 (by decide +kernel)) (
    empty)))))))))
theorem t1039 : Blocks (decode 7 3211100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t755 (by decide +kernel)) (
    each (step 1 65743210 57643210 t798 (by decide +kernel)) (
    each (step 2 67543210 67543210 t804 (by decide +kernel)) (
    each (step 3 76543210 76543210 t805 (by decide +kernel)) (
    each (step 4 76543210 76543210 t806 (by decide +kernel)) (
    each (step 5 76534210 76534210 t806 (by decide +kernel)) (
    each (step 6 76543210 76543210 t807 (by decide +kernel)) (
    each (step 7 76543210 76543210 t808 (by decide +kernel)) (
    empty)))))))))
theorem t1040 : Blocks (decode 7 6211100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t756 (by decide +kernel)) (
    each (step 1 65743210 57643210 t799 (by decide +kernel)) (
    each (step 2 64327501 37265401 t816 (by decide +kernel)) (
    each (step 3 67543210 67543210 t807 (by decide +kernel)) (
    each (step 4 67542310 67542310 t807 (by decide +kernel)) (
    each (step 5 67532410 67524310 t807 (by decide +kernel)) (
    each (step 6 76432501 76254301 t846 (by decide +kernel)) (
    each (step 7 76432501 76254301 t847 (by decide +kernel)) (
    empty)))))))))
theorem t1041 : Blocks (decode 7 3311100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t757 (by decide +kernel)) (
    each (step 1 65743210 57643210 t800 (by decide +kernel)) (
    each (step 2 65743210 57643210 t805 (by decide +kernel)) (
    each (step 3 76543210 76543210 t809 (by decide +kernel)) (
    each (step 4 76543210 76543210 t810 (by decide +kernel)) (
    each (step 5 76534210 76534210 t810 (by decide +kernel)) (
    each (step 6 76543210 76543210 t811 (by decide +kernel)) (
    each (step 7 75643210 75643210 t811 (by decide +kernel)) (
    empty)))))))))
theorem t1042 : Blocks (decode 7 4311100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t758 (by decide +kernel)) (
    each (step 1 65743210 57643210 t801 (by decide +kernel)) (
    each (step 2 65743210 57643210 t806 (by decide +kernel)) (
    each (step 3 67543210 67543210 t810 (by decide +kernel)) (
    each (step 4 57642310 65742310 t810 (by decide +kernel)) (
    each (step 5 76543210 76543210 t812 (by decide +kernel)) (
    each (step 6 76543210 76543210 t813 (by decide +kernel)) (
    each (step 7 75642310 75642310 t813 (by decide +kernel)) (
    empty)))))))))
theorem t1043 : Blocks (decode 7 6311100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t759 (by decide +kernel)) (
    each (step 1 65743210 57643210 t802 (by decide +kernel)) (
    each (step 2 65743210 57643210 t808 (by decide +kernel)) (
    each (step 3 67543210 67543210 t811 (by decide +kernel)) (
    each (step 4 67543210 67543210 t813 (by decide +kernel)) (
    each (step 5 67534210 67534210 t813 (by decide +kernel)) (
    each (step 6 76543210 76543210 t814 (by decide +kernel)) (
    each (step 7 76543210 76543210 t815 (by decide +kernel)) (
    empty)))))))))
theorem t1044 : Blocks (decode 7 3221100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t761 (by decide +kernel)) (
    each (step 1 65473210 47653210 t804 (by decide +kernel)) (
    each (step 2 67543210 67543210 t816 (by decide +kernel)) (
    each (step 3 76543210 76543210 t817 (by decide +kernel)) (
    each (step 4 76543210 76543210 t818 (by decide +kernel)) (
    each (step 5 76543210 76543210 t819 (by decide +kernel)) (
    each (step 6 76453210 76453210 t819 (by decide +kernel)) (
    each (step 7 76543210 76543210 t820 (by decide +kernel)) (
    empty)))))))))
theorem t1045 : Blocks (decode 7 3321100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t763 (by decide +kernel)) (
    each (step 1 65473210 47653210 t805 (by decide +kernel)) (
    each (step 2 65743210 57643210 t817 (by decide +kernel)) (
    each (step 3 76543210 76543210 t821 (by decide +kernel)) (
    each (step 4 76543210 76543210 t822 (by decide +kernel)) (
    each (step 5 76543210 76543210 t823 (by decide +kernel)) (
    each (step 6 76543210 76543210 t824 (by decide +kernel)) (
    each (step 7 75643210 75643210 t824 (by decide +kernel)) (
    empty)))))))))
theorem t1046 : Blocks (decode 7 4321100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t764 (by decide +kernel)) (
    each (step 1 65473210 47653210 t806 (by decide +kernel)) (
    each (step 2 65743210 57643210 t818 (by decide +kernel)) (
    each (step 3 67543210 67543210 t822 (by decide +kernel)) (
    each (step 4 57642310 65742310 t822 (by decide +kernel)) (
    each (step 5 76543210 76543210 t825 (by decide +kernel)) (
    each (step 6 76543210 76543210 t826 (by decide +kernel)) (
    each (step 7 75642310 75642310 t826 (by decide +kernel)) (
    empty)))))))))
theorem t1047 : Blocks (decode 7 5321100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t765 (by decide +kernel)) (
    each (step 1 65473210 47653210 t807 (by decide +kernel)) (
    each (step 2 65743210 57643210 t819 (by decide +kernel)) (
    each (step 3 67543210 67543210 t823 (by decide +kernel)) (
    each (step 4 67543210 67543210 t825 (by decide +kernel)) (
    each (step 5 57632401 65724301 t849 (by decide +kernel)) (
    each (step 6 76543210 76543210 t827 (by decide +kernel)) (
    each (step 7 75632401 75624301 t851 (by decide +kernel)) (
    empty)))))))))
theorem t1048 : Blocks (decode 7 6321100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t766 (by decide +kernel)) (
    each (step 1 65473210 47653210 t808 (by decide +kernel)) (
    each (step 2 65743210 57643210 t820 (by decide +kernel)) (
    each (step 3 67543210 67543210 t824 (by decide +kernel)) (
    each (step 4 67543210 67543210 t826 (by decide +kernel)) (
    each (step 5 67543210 67543210 t827 (by decide +kernel)) (
    each (step 6 76543210 76543210 t828 (by decide +kernel)) (
    each (step 7 76543210 76543210 t829 (by decide +kernel)) (
    empty)))))))))
theorem t1049 : Blocks (decode 7 3331100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t767 (by decide +kernel)) (
    each (step 1 65473210 47653210 t809 (by decide +kernel)) (
    each (step 2 65473210 47653210 t821 (by decide +kernel)) (
    each (step 3 76543210 76543210 t830 (by decide +kernel)) (
    each (step 4 76543210 76543210 t831 (by decide +kernel)) (
    each (step 5 76543210 76543210 t832 (by decide +kernel)) (
    each (step 6 76453210 76453210 t832 (by decide +kernel)) (
    each (step 7 75463210 74653210 t832 (by decide +kernel)) (
    empty)))))))))
theorem t1050 : Blocks (decode 7 4331100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t768 (by decide +kernel)) (
    each (step 1 65473210 47653210 t810 (by decide +kernel)) (
    each (step 2 65473210 47653210 t822 (by decide +kernel)) (
    each (step 3 67543210 67543210 t831 (by decide +kernel)) (
    each (step 4 76543210 76543210 t833 (by decide +kernel)) (
    each (step 5 76543210 76543210 t834 (by decide +kernel)) (
    each (step 6 76453210 76453210 t834 (by decide +kernel)) (
    each (step 7 75462310 74652310 t838 (by decide +kernel)) (
    empty)))))))))
theorem t1051 : Blocks (decode 7 5331100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t769 (by decide +kernel)) (
    each (step 1 65473210 47653210 t811 (by decide +kernel)) (
    each (step 2 65473210 47653210 t824 (by decide +kernel)) (
    each (step 3 67543210 67543210 t832 (by decide +kernel)) (
    each (step 4 67543210 67543210 t834 (by decide +kernel)) (
    each (step 5 76543210 76543210 t835 (by decide +kernel)) (
    each (step 6 76543210 76543210 t836 (by decide +kernel)) (
    each (step 7 76543210 76543210 t837 (by decide +kernel)) (
    empty)))))))))
theorem t1052 : Blocks (decode 7 5431100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t770 (by decide +kernel)) (
    each (step 1 65473210 47653210 t813 (by decide +kernel)) (
    each (step 2 65473210 47653210 t826 (by decide +kernel)) (
    each (step 3 65743210 57643210 t834 (by decide +kernel)) (
    each (step 4 67543210 67543210 t838 (by decide +kernel)) (
    each (step 5 76543210 76543210 t839 (by decide +kernel)) (
    each (step 6 76543210 76543210 t840 (by decide +kernel)) (
    each (step 7 76543210 76543210 t841 (by decide +kernel)) (
    empty)))))))))
theorem t1053 : Blocks (decode 7 5531100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t771 (by decide +kernel)) (
    each (step 1 65473210 47653210 t814 (by decide +kernel)) (
    each (step 2 65473210 47653210 t828 (by decide +kernel)) (
    each (step 3 65743210 57643210 t835 (by decide +kernel)) (
    each (step 4 65743210 57643210 t839 (by decide +kernel)) (
    each (step 5 76543210 76543210 t842 (by decide +kernel)) (
    each (step 6 76543210 76543210 t843 (by decide +kernel)) (
    each (step 7 75643210 75643210 t843 (by decide +kernel)) (
    empty)))))))))
theorem t1054 : Blocks (decode 7 6531100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t772 (by decide +kernel)) (
    each (step 1 65473210 47653210 t815 (by decide +kernel)) (
    each (step 2 65473210 47653210 t829 (by decide +kernel)) (
    each (step 3 65743210 57643210 t837 (by decide +kernel)) (
    each (step 4 65743210 57643210 t841 (by decide +kernel)) (
    each (step 5 67543210 67543210 t843 (by decide +kernel)) (
    each (step 6 76543210 76543210 t844 (by decide +kernel)) (
    each (step 7 76543210 76543210 t845 (by decide +kernel)) (
    empty)))))))))
theorem t1055 : Blocks (decode 7 3322100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t774 (by decide +kernel)) (
    each (step 1 65437210 37654210 t817 (by decide +kernel)) (
    each (step 2 65743210 57643210 t846 (by decide +kernel)) (
    each (step 3 76543210 76543210 t848 (by decide +kernel)) (
    each (step 4 76543210 76543210 t849 (by decide +kernel)) (
    each (step 5 76534210 76534210 t849 (by decide +kernel)) (
    each (step 6 76543210 76543210 t850 (by decide +kernel)) (
    each (step 7 75643210 75643210 t850 (by decide +kernel)) (
    empty)))))))))
theorem t1056 : Blocks (decode 7 6322100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t775 (by decide +kernel)) (
    each (step 1 65437210 37654210 t820 (by decide +kernel)) (
    each (step 2 65743210 57643210 t847 (by decide +kernel)) (
    each (step 3 67543210 67543210 t850 (by decide +kernel)) (
    each (step 4 67543210 67543210 t851 (by decide +kernel)) (
    each (step 5 67534210 67534210 t851 (by decide +kernel)) (
    each (step 6 76543210 76543210 t852 (by decide +kernel)) (
    each (step 7 76543210 76543210 t853 (by decide +kernel)) (
    empty)))))))))
theorem t1057 : Blocks (decode 7 3332100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t779 (by decide +kernel)) (
    each (step 1 65437210 37654210 t821 (by decide +kernel)) (
    each (step 2 65473210 47653210 t848 (by decide +kernel)) (
    each (step 3 76543210 76543210 t854 (by decide +kernel)) (
    each (step 4 76543210 76543210 t855 (by decide +kernel)) (
    each (step 5 76543210 76543210 t856 (by decide +kernel)) (
    each (step 6 76453210 76453210 t856 (by decide +kernel)) (
    each (step 7 75463210 74653210 t856 (by decide +kernel)) (
    empty)))))))))
theorem t1058 : Blocks (decode 7 4332100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t780 (by decide +kernel)) (
    each (step 1 65437210 37654210 t823 (by decide +kernel)) (
    each (step 2 65473210 47653210 t849 (by decide +kernel)) (
    each (step 3 67543210 67543210 t855 (by decide +kernel)) (
    each (step 4 76543210 76543210 t857 (by decide +kernel)) (
    each (step 5 76543210 76543210 t858 (by decide +kernel)) (
    each (step 6 76453210 76453210 t858 (by decide +kernel)) (
    each (step 7 75462301 74652301 t862 (by decide +kernel)) (
    empty)))))))))
theorem t1059 : Blocks (decode 7 5332100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t781 (by decide +kernel)) (
    each (step 1 65437210 37654210 t824 (by decide +kernel)) (
    each (step 2 65473210 47653210 t850 (by decide +kernel)) (
    each (step 3 67543210 67543210 t856 (by decide +kernel)) (
    each (step 4 67543210 67543210 t858 (by decide +kernel)) (
    each (step 5 76543210 76543210 t859 (by decide +kernel)) (
    each (step 6 76543210 76543210 t860 (by decide +kernel)) (
    each (step 7 76543210 76543210 t861 (by decide +kernel)) (
    empty)))))))))
theorem t1060 : Blocks (decode 7 5432100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t782 (by decide +kernel)) (
    each (step 1 65437210 37654210 t827 (by decide +kernel)) (
    each (step 2 65473210 47653210 t851 (by decide +kernel)) (
    each (step 3 65743210 57643210 t858 (by decide +kernel)) (
    each (step 4 67543210 67543210 t862 (by decide +kernel)) (
    each (step 5 76543210 76543210 t863 (by decide +kernel)) (
    each (step 6 76543210 76543210 t864 (by decide +kernel)) (
    each (step 7 76543210 76543210 t865 (by decide +kernel)) (
    empty)))))))))
theorem t1061 : Blocks (decode 7 5532100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t783 (by decide +kernel)) (
    each (step 1 65437210 37654210 t828 (by decide +kernel)) (
    each (step 2 65473210 47653210 t852 (by decide +kernel)) (
    each (step 3 65743210 57643210 t859 (by decide +kernel)) (
    each (step 4 65743210 57643210 t863 (by decide +kernel)) (
    each (step 5 76543210 76543210 t866 (by decide +kernel)) (
    each (step 6 76543210 76543210 t867 (by decide +kernel)) (
    each (step 7 75643210 75643210 t867 (by decide +kernel)) (
    empty)))))))))
theorem t1062 : Blocks (decode 7 6532100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t784 (by decide +kernel)) (
    each (step 1 65437210 37654210 t829 (by decide +kernel)) (
    each (step 2 65473210 47653210 t853 (by decide +kernel)) (
    each (step 3 65743210 57643210 t861 (by decide +kernel)) (
    each (step 4 65743210 57643210 t865 (by decide +kernel)) (
    each (step 5 67543210 67543210 t867 (by decide +kernel)) (
    each (step 6 76543210 76543210 t868 (by decide +kernel)) (
    each (step 7 76543210 76543210 t869 (by decide +kernel)) (
    empty)))))))))
theorem t1063 : Blocks (decode 7 3333100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t785 (by decide +kernel)) (
    each (step 1 65437210 37654210 t830 (by decide +kernel)) (
    each (step 2 65437210 37654210 t854 (by decide +kernel)) (
    each (step 3 76543210 76543210 t870 (by decide +kernel)) (
    each (step 4 76543210 76543210 t871 (by decide +kernel)) (
    each (step 5 76534210 76534210 t871 (by decide +kernel)) (
    each (step 6 76435210 76354210 t871 (by decide +kernel)) (
    each (step 7 75436210 73654210 t871 (by decide +kernel)) (
    empty)))))))))
theorem t1064 : Blocks (decode 7 4333100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t786 (by decide +kernel)) (
    each (step 1 65437210 37654210 t832 (by decide +kernel)) (
    each (step 2 65437210 37654210 t856 (by decide +kernel)) (
    each (step 3 67543210 67543210 t871 (by decide +kernel)) (
    each (step 4 76543210 76543210 t872 (by decide +kernel)) (
    each (step 5 76543210 76543210 t873 (by decide +kernel)) (
    each (step 6 76453210 76453210 t873 (by decide +kernel)) (
    each (step 7 76543210 76543210 t874 (by decide +kernel)) (
    empty)))))))))
theorem t1065 : Blocks (decode 7 4433100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t787 (by decide +kernel)) (
    each (step 1 65437210 37654210 t835 (by decide +kernel)) (
    each (step 2 65437210 37654210 t859 (by decide +kernel)) (
    each (step 3 65743210 57643210 t872 (by decide +kernel)) (
    each (step 4 76543210 76543210 t875 (by decide +kernel)) (
    each (step 5 76543210 76543210 t876 (by decide +kernel)) (
    each (step 6 76543210 76543210 t877 (by decide +kernel)) (
    each (step 7 75643210 75643210 t877 (by decide +kernel)) (
    empty)))))))))
theorem t1066 : Blocks (decode 7 5433100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t788 (by decide +kernel)) (
    each (step 1 65437210 37654210 t836 (by decide +kernel)) (
    each (step 2 65437210 37654210 t860 (by decide +kernel)) (
    each (step 3 65743210 57643210 t873 (by decide +kernel)) (
    each (step 4 67543210 67543210 t876 (by decide +kernel)) (
    each (step 5 57634210 65734210 t876 (by decide +kernel)) (
    each (step 6 76543210 76543210 t878 (by decide +kernel)) (
    each (step 7 75634210 75634210 t878 (by decide +kernel)) (
    empty)))))))))
theorem t1067 : Blocks (decode 7 6433100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t789 (by decide +kernel)) (
    each (step 1 65437210 37654210 t837 (by decide +kernel)) (
    each (step 2 65437210 37654210 t861 (by decide +kernel)) (
    each (step 3 65743210 57643210 t874 (by decide +kernel)) (
    each (step 4 67543210 67543210 t877 (by decide +kernel)) (
    each (step 5 67543210 67543210 t878 (by decide +kernel)) (
    each (step 6 76543210 76543210 t879 (by decide +kernel)) (
    each (step 7 76543210 76543210 t880 (by decide +kernel)) (
    empty)))))))))
theorem t1068 : Blocks (decode 7 4443100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t790 (by decide +kernel)) (
    each (step 1 65437210 37654210 t842 (by decide +kernel)) (
    each (step 2 65437210 37654210 t866 (by decide +kernel)) (
    each (step 3 65473210 47653210 t875 (by decide +kernel)) (
    each (step 4 76543210 76543210 t881 (by decide +kernel)) (
    each (step 5 76543210 76543210 t882 (by decide +kernel)) (
    each (step 6 76453210 76453210 t882 (by decide +kernel)) (
    each (step 7 75463210 74653210 t882 (by decide +kernel)) (
    empty)))))))))
theorem t1069 : Blocks (decode 7 5443100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t791 (by decide +kernel)) (
    each (step 1 65437210 37654210 t843 (by decide +kernel)) (
    each (step 2 65437210 37654210 t867 (by decide +kernel)) (
    each (step 3 65473210 47653210 t877 (by decide +kernel)) (
    each (step 4 67543210 67543210 t882 (by decide +kernel)) (
    each (step 5 76543210 76543210 t883 (by decide +kernel)) (
    each (step 6 76543210 76543210 t884 (by decide +kernel)) (
    each (step 7 76543210 76543210 t885 (by decide +kernel)) (
    empty)))))))))
theorem t1070 : Blocks (decode 7 5543100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t792 (by decide +kernel)) (
    each (step 1 65437210 37654210 t844 (by decide +kernel)) (
    each (step 2 65437210 37654210 t868 (by decide +kernel)) (
    each (step 3 65473210 47653210 t879 (by decide +kernel)) (
    each (step 4 65743210 57643210 t883 (by decide +kernel)) (
    each (step 5 76543210 76543210 t886 (by decide +kernel)) (
    each (step 6 76543210 76543210 t887 (by decide +kernel)) (
    each (step 7 75643210 75643210 t887 (by decide +kernel)) (
    empty)))))))))
theorem t1071 : Blocks (decode 7 6543100) :=
  grow _ (by decide) (
    each (step 0 65432710 27654310 t793 (by decide +kernel)) (
    each (step 1 65437210 37654210 t845 (by decide +kernel)) (
    each (step 2 65437210 37654210 t869 (by decide +kernel)) (
    each (step 3 65473210 47653210 t880 (by decide +kernel)) (
    each (step 4 65743210 57643210 t885 (by decide +kernel)) (
    each (step 5 67543210 67543210 t887 (by decide +kernel)) (
    each (step 6 76543210 76543210 t888 (by decide +kernel)) (
    each (step 7 76543210 76543210 t889 (by decide +kernel)) (
    empty)))))))))
theorem t1072 : Blocks (decode 7 1111110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t794 (by decide +kernel)) (
    each (step 1 76543210 76543210 t890 (by decide +kernel)) (
    each (step 2 76543210 76543210 t891 (by decide +kernel)) (
    each (step 3 76543120 76543120 t891 (by decide +kernel)) (
    each (step 4 76542130 76541320 t891 (by decide +kernel)) (
    each (step 5 76532140 76514320 t891 (by decide +kernel)) (
    each (step 6 76432150 76154320 t891 (by decide +kernel)) (
    each (step 7 75432160 71654320 t891 (by decide +kernel)) (
    empty)))))))))
theorem t1073 : Blocks (decode 7 2111110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t796 (by decide +kernel)) (
    each (step 1 67543210 67543210 t891 (by decide +kernel)) (
    each (step 2 76543210 76543210 t892 (by decide +kernel)) (
    each (step 3 76543210 76543210 t893 (by decide +kernel)) (
    each (step 4 76542310 76542310 t893 (by decide +kernel)) (
    each (step 5 76532410 76524310 t893 (by decide +kernel)) (
    each (step 6 76432510 76254310 t893 (by decide +kernel)) (
    each (step 7 76543210 76543210 t894 (by decide +kernel)) (
    empty)))))))))
theorem t1074 : Blocks (decode 7 2211110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t800 (by decide +kernel)) (
    each (step 1 65743210 57643210 t892 (by decide +kernel)) (
    each (step 2 76543210 76543210 t895 (by decide +kernel)) (
    each (step 3 76543210 76543210 t896 (by decide +kernel)) (
    each (step 4 76542310 76542310 t896 (by decide +kernel)) (
    each (step 5 76532410 76524310 t896 (by decide +kernel)) (
    each (step 6 76543210 76543210 t897 (by decide +kernel)) (
    each (step 7 75643210 75643210 t897 (by decide +kernel)) (
    empty)))))))))
theorem t1075 : Blocks (decode 7 3211110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t801 (by decide +kernel)) (
    each (step 1 65743210 57643210 t893 (by decide +kernel)) (
    each (step 2 67543210 67543210 t896 (by decide +kernel)) (
    each (step 3 57643120 65743120 t896 (by decide +kernel)) (
    each (step 4 76543210 76543210 t898 (by decide +kernel)) (
    each (step 5 76534210 76534210 t898 (by decide +kernel)) (
    each (step 6 76543210 76543210 t899 (by decide +kernel)) (
    each (step 7 75643120 75643120 t899 (by decide +kernel)) (
    empty)))))))))
theorem t1076 : Blocks (decode 7 6211110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t802 (by decide +kernel)) (
    each (step 1 65743210 57643210 t894 (by decide +kernel)) (
    each (step 2 67543210 67543210 t897 (by decide +kernel)) (
    each (step 3 67543210 67543210 t899 (by decide +kernel)) (
    each (step 4 67542310 67542310 t899 (by decide +kernel)) (
    each (step 5 67532410 67524310 t899 (by decide +kernel)) (
    each (step 6 76543210 76543210 t900 (by decide +kernel)) (
    each (step 7 76543210 76543210 t901 (by decide +kernel)) (
    empty)))))))))
theorem t1077 : Blocks (decode 7 2221110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t809 (by decide +kernel)) (
    each (step 1 65473210 47653210 t895 (by decide +kernel)) (
    each (step 2 76543210 76543210 t902 (by decide +kernel)) (
    each (step 3 76543210 76543210 t903 (by decide +kernel)) (
    each (step 4 76542310 76542310 t903 (by decide +kernel)) (
    each (step 5 76543210 76543210 t904 (by decide +kernel)) (
    each (step 6 76453210 76453210 t904 (by decide +kernel)) (
    each (step 7 75463210 74653210 t904 (by decide +kernel)) (
    empty)))))))))
theorem t1078 : Blocks (decode 7 3221110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t810 (by decide +kernel)) (
    each (step 1 65473210 47653210 t896 (by decide +kernel)) (
    each (step 2 67543210 67543210 t903 (by decide +kernel)) (
    each (step 3 76543210 76543210 t905 (by decide +kernel)) (
    each (step 4 76543210 76543210 t906 (by decide +kernel)) (
    each (step 5 76543210 76543210 t907 (by decide +kernel)) (
    each (step 6 76453210 76453210 t907 (by decide +kernel)) (
    each (step 7 75463120 74653120 t911 (by decide +kernel)) (
    empty)))))))))
theorem t1079 : Blocks (decode 7 5221110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t811 (by decide +kernel)) (
    each (step 1 65473210 47653210 t897 (by decide +kernel)) (
    each (step 2 67543210 67543210 t904 (by decide +kernel)) (
    each (step 3 67543210 67543210 t907 (by decide +kernel)) (
    each (step 4 67542310 67542310 t907 (by decide +kernel)) (
    each (step 5 76543210 76543210 t908 (by decide +kernel)) (
    each (step 6 76543210 76543210 t909 (by decide +kernel)) (
    each (step 7 76543210 76543210 t910 (by decide +kernel)) (
    empty)))))))))
theorem t1080 : Blocks (decode 7 4321110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t812 (by decide +kernel)) (
    each (step 1 65473210 47653210 t898 (by decide +kernel)) (
    each (step 2 65743210 57643210 t906 (by decide +kernel)) (
    each (step 3 64753120 57463120 t906 (by decide +kernel)) (
    each (step 4 54762130 54761320 t906 (by decide +kernel)) (
    each (step 5 76543210 76543210 t912 (by decide +kernel)) (
    each (step 6 76453120 76453120 t912 (by decide +kernel)) (
    each (step 7 75462130 74651320 t912 (by decide +kernel)) (
    empty)))))))))
theorem t1081 : Blocks (decode 7 5321110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t813 (by decide +kernel)) (
    each (step 1 65473210 47653210 t899 (by decide +kernel)) (
    each (step 2 65743210 57643210 t907 (by decide +kernel)) (
    each (step 3 67543210 67543210 t911 (by decide +kernel)) (
    each (step 4 67543210 67543210 t912 (by decide +kernel)) (
    each (step 5 76543210 76543210 t913 (by decide +kernel)) (
    each (step 6 76543210 76543210 t914 (by decide +kernel)) (
    each (step 7 76543210 76543210 t915 (by decide +kernel)) (
    empty)))))))))
theorem t1082 : Blocks (decode 7 5521110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t814 (by decide +kernel)) (
    each (step 1 65473210 47653210 t900 (by decide +kernel)) (
    each (step 2 65743210 57643210 t908 (by decide +kernel)) (
    each (step 3 65743210 57643210 t913 (by decide +kernel)) (
    each (step 4 65742310 57642310 t913 (by decide +kernel)) (
    each (step 5 76543210 76543210 t916 (by decide +kernel)) (
    each (step 6 76543210 76543210 t917 (by decide +kernel)) (
    each (step 7 75643210 75643210 t917 (by decide +kernel)) (
    empty)))))))))
theorem t1083 : Blocks (decode 7 6521110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t815 (by decide +kernel)) (
    each (step 1 65473210 47653210 t901 (by decide +kernel)) (
    each (step 2 65743210 57643210 t910 (by decide +kernel)) (
    each (step 3 65743210 57643210 t915 (by decide +kernel)) (
    each (step 4 65742310 57642310 t915 (by decide +kernel)) (
    each (step 5 67543210 67543210 t917 (by decide +kernel)) (
    each (step 6 76543210 76543210 t918 (by decide +kernel)) (
    each (step 7 76543210 76543210 t919 (by decide +kernel)) (
    empty)))))))))
theorem t1084 : Blocks (decode 7 2222110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t830 (by decide +kernel)) (
    each (step 1 65437210 37654210 t902 (by decide +kernel)) (
    each (step 2 76543210 76543210 t920 (by decide +kernel)) (
    each (step 3 76543210 76543210 t921 (by decide +kernel)) (
    each (step 4 76543210 76543210 t922 (by decide +kernel)) (
    each (step 5 76534210 76534210 t922 (by decide +kernel)) (
    each (step 6 76435210 76354210 t922 (by decide +kernel)) (
    each (step 7 75436210 73654210 t922 (by decide +kernel)) (
    empty)))))))))
theorem t1085 : Blocks (decode 7 3222110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t831 (by decide +kernel)) (
    each (step 1 65437210 37654210 t903 (by decide +kernel)) (
    each (step 2 67543210 67543210 t921 (by decide +kernel)) (
    each (step 3 76543210 76543210 t923 (by decide +kernel)) (
    each (step 4 76543210 76543210 t924 (by decide +kernel)) (
    each (step 5 76534210 76534210 t924 (by decide +kernel)) (
    each (step 6 76435210 76354210 t924 (by decide +kernel)) (
    each (step 7 76543210 76543210 t925 (by decide +kernel)) (
    empty)))))))))
theorem t1086 : Blocks (decode 7 4222110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t832 (by decide +kernel)) (
    each (step 1 65437210 37654210 t904 (by decide +kernel)) (
    each (step 2 67543210 67543210 t922 (by decide +kernel)) (
    each (step 3 67543210 67543210 t924 (by decide +kernel)) (
    each (step 4 76543210 76543210 t926 (by decide +kernel)) (
    each (step 5 76543210 76543210 t927 (by decide +kernel)) (
    each (step 6 76453210 76453210 t927 (by decide +kernel)) (
    each (step 7 76543210 76543210 t928 (by decide +kernel)) (
    empty)))))))))
theorem t1087 : Blocks (decode 7 3322110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t833 (by decide +kernel)) (
    each (step 1 65437210 37654210 t905 (by decide +kernel)) (
    each (step 2 65743210 57643210 t923 (by decide +kernel)) (
    each (step 3 43765120 54376120 t923 (by decide +kernel)) (
    each (step 4 76543210 76543210 t929 (by decide +kernel)) (
    each (step 5 76534210 76534210 t929 (by decide +kernel)) (
    each (step 6 74365120 74365120 t929 (by decide +kernel)) (
    each (step 7 74356120 73465120 t929 (by decide +kernel)) (
    empty)))))))))
theorem t1088 : Blocks (decode 7 4322110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t834 (by decide +kernel)) (
    each (step 1 65437210 37654210 t907 (by decide +kernel)) (
    each (step 2 65743210 57643210 t924 (by decide +kernel)) (
    each (step 3 67543210 67543210 t929 (by decide +kernel)) (
    each (step 4 76543210 76543210 t930 (by decide +kernel)) (
    each (step 5 76543210 76543210 t931 (by decide +kernel)) (
    each (step 6 76543210 76543210 t932 (by decide +kernel)) (
    each (step 7 76543210 76543210 t933 (by decide +kernel)) (
    empty)))))))))
theorem t1089 : Blocks (decode 7 4422110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t835 (by decide +kernel)) (
    each (step 1 65437210 37654210 t908 (by decide +kernel)) (
    each (step 2 65743210 57643210 t926 (by decide +kernel)) (
    each (step 3 65743210 57643210 t930 (by decide +kernel)) (
    each (step 4 76543210 76543210 t934 (by decide +kernel)) (
    each (step 5 76543210 76543210 t935 (by decide +kernel)) (
    each (step 6 76543210 76543210 t936 (by decide +kernel)) (
    each (step 7 75643210 75643210 t936 (by decide +kernel)) (
    empty)))))))))
theorem t1090 : Blocks (decode 7 5422110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t836 (by decide +kernel)) (
    each (step 1 65437210 37654210 t909 (by decide +kernel)) (
    each (step 2 65743210 57643210 t927 (by decide +kernel)) (
    each (step 3 65743210 57643210 t931 (by decide +kernel)) (
    each (step 4 67543210 67543210 t935 (by decide +kernel)) (
    each (step 5 57634210 65734210 t935 (by decide +kernel)) (
    each (step 6 76543210 76543210 t937 (by decide +kernel)) (
    each (step 7 75634210 75634210 t937 (by decide +kernel)) (
    empty)))))))))
theorem t1091 : Blocks (decode 7 6422110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t837 (by decide +kernel)) (
    each (step 1 65437210 37654210 t910 (by decide +kernel)) (
    each (step 2 65743210 57643210 t928 (by decide +kernel)) (
    each (step 3 65743210 57643210 t933 (by decide +kernel)) (
    each (step 4 67543210 67543210 t936 (by decide +kernel)) (
    each (step 5 67543210 67543210 t937 (by decide +kernel)) (
    each (step 6 76543210 76543210 t938 (by decide +kernel)) (
    each (step 7 76543210 76543210 t939 (by decide +kernel)) (
    empty)))))))))
theorem t1092 : Blocks (decode 7 4332110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t838 (by decide +kernel)) (
    each (step 1 65437210 37654210 t911 (by decide +kernel)) (
    each (step 2 65473210 47653210 t929 (by decide +kernel)) (
    each (step 3 63754120 57436120 t925 (by decide +kernel)) (
    each (step 4 76543210 76543210 t940 (by decide +kernel)) (
    each (step 5 67354120 67435120 t932 (by decide +kernel)) (
    each (step 6 67345120 67345120 t932 (by decide +kernel)) (
    each (step 7 76543210 76543210 t941 (by decide +kernel)) (
    empty)))))))))
theorem t1093 : Blocks (decode 7 4432110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t839 (by decide +kernel)) (
    each (step 1 65437210 37654210 t913 (by decide +kernel)) (
    each (step 2 65473210 47653210 t930 (by decide +kernel)) (
    each (step 3 65743210 57643210 t940 (by decide +kernel)) (
    each (step 4 76543210 76543210 t942 (by decide +kernel)) (
    each (step 5 76543210 76543210 t943 (by decide +kernel)) (
    each (step 6 76543210 76543210 t944 (by decide +kernel)) (
    each (step 7 75643210 75643210 t944 (by decide +kernel)) (
    empty)))))))))
theorem t1094 : Blocks (decode 7 5432110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t840 (by decide +kernel)) (
    each (step 1 65437210 37654210 t914 (by decide +kernel)) (
    each (step 2 65473210 47653210 t932 (by decide +kernel)) (
    each (step 3 56374120 46735120 t932 (by decide +kernel)) (
    each (step 4 67543210 67543210 t943 (by decide +kernel)) (
    each (step 5 57634120 65734120 t943 (by decide +kernel)) (
    each (step 6 76543210 76543210 t945 (by decide +kernel)) (
    each (step 7 75634120 75634120 t945 (by decide +kernel)) (
    empty)))))))))
theorem t1095 : Blocks (decode 7 6432110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t841 (by decide +kernel)) (
    each (step 1 65437210 37654210 t915 (by decide +kernel)) (
    each (step 2 65473210 47653210 t933 (by decide +kernel)) (
    each (step 3 65743210 57643210 t941 (by decide +kernel)) (
    each (step 4 67543210 67543210 t944 (by decide +kernel)) (
    each (step 5 67543210 67543210 t945 (by decide +kernel)) (
    each (step 6 76543210 76543210 t946 (by decide +kernel)) (
    each (step 7 76543210 76543210 t947 (by decide +kernel)) (
    empty)))))))))
theorem t1096 : Blocks (decode 7 4442110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t842 (by decide +kernel)) (
    each (step 1 65437210 37654210 t916 (by decide +kernel)) (
    each (step 2 65473210 47653210 t934 (by decide +kernel)) (
    each (step 3 65473210 47653210 t942 (by decide +kernel)) (
    each (step 4 76543210 76543210 t948 (by decide +kernel)) (
    each (step 5 76543210 76543210 t949 (by decide +kernel)) (
    each (step 6 76453210 76453210 t949 (by decide +kernel)) (
    each (step 7 75463210 74653210 t949 (by decide +kernel)) (
    empty)))))))))
theorem t1097 : Blocks (decode 7 5442110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t843 (by decide +kernel)) (
    each (step 1 65437210 37654210 t917 (by decide +kernel)) (
    each (step 2 65473210 47653210 t936 (by decide +kernel)) (
    each (step 3 65473210 47653210 t944 (by decide +kernel)) (
    each (step 4 67543210 67543210 t949 (by decide +kernel)) (
    each (step 5 76543210 76543210 t950 (by decide +kernel)) (
    each (step 6 76543210 76543210 t951 (by decide +kernel)) (
    each (step 7 76543210 76543210 t952 (by decide +kernel)) (
    empty)))))))))
theorem t1098 : Blocks (decode 7 5542110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t844 (by decide +kernel)) (
    each (step 1 65437210 37654210 t918 (by decide +kernel)) (
    each (step 2 65473210 47653210 t938 (by decide +kernel)) (
    each (step 3 65473210 47653210 t946 (by decide +kernel)) (
    each (step 4 65743210 57643210 t950 (by decide +kernel)) (
    each (step 5 76543210 76543210 t953 (by decide +kernel)) (
    each (step 6 76543210 76543210 t954 (by decide +kernel)) (
    each (step 7 75643210 75643210 t954 (by decide +kernel)) (
    empty)))))))))
theorem t1099 : Blocks (decode 7 6542110) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t845 (by decide +kernel)) (
    each (step 1 65437210 37654210 t919 (by decide +kernel)) (
    each (step 2 65473210 47653210 t939 (by decide +kernel)) (
    each (step 3 65473210 47653210 t947 (by decide +kernel)) (
    each (step 4 65743210 57643210 t952 (by decide +kernel)) (
    each (step 5 67543210 67543210 t954 (by decide +kernel)) (
    each (step 6 76543210 76543210 t955 (by decide +kernel)) (
    each (step 7 76543210 76543210 t956 (by decide +kernel)) (
    empty)))))))))
theorem t1100 : Blocks (decode 7 2222210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t870 (by decide +kernel)) (
    each (step 1 65432710 27654310 t920 (by decide +kernel)) (
    each (step 2 76543210 76543210 t957 (by decide +kernel)) (
    each (step 3 76543210 76543210 t958 (by decide +kernel)) (
    each (step 4 76542310 76542310 t958 (by decide +kernel)) (
    each (step 5 76532410 76524310 t958 (by decide +kernel)) (
    each (step 6 76432510 76254310 t958 (by decide +kernel)) (
    each (step 7 75432610 72654310 t958 (by decide +kernel)) (
    empty)))))))))
theorem t1101 : Blocks (decode 7 3222210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t871 (by decide +kernel)) (
    each (step 1 65432710 27654310 t922 (by decide +kernel)) (
    each (step 2 67543210 67543210 t958 (by decide +kernel)) (
    each (step 3 76543210 76543210 t959 (by decide +kernel)) (
    each (step 4 76543210 76543210 t960 (by decide +kernel)) (
    each (step 5 76534210 76534210 t960 (by decide +kernel)) (
    each (step 6 76435210 76354210 t960 (by decide +kernel)) (
    each (step 7 76543210 76543210 t961 (by decide +kernel)) (
    empty)))))))))
theorem t1102 : Blocks (decode 7 3322210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t872 (by decide +kernel)) (
    each (step 1 65432710 27654310 t926 (by decide +kernel)) (
    each (step 2 65743210 57643210 t959 (by decide +kernel)) (
    each (step 3 76543210 76543210 t962 (by decide +kernel)) (
    each (step 4 76543210 76543210 t963 (by decide +kernel)) (
    each (step 5 76534210 76534210 t963 (by decide +kernel)) (
    each (step 6 76543210 76543210 t964 (by decide +kernel)) (
    each (step 7 75643210 75643210 t964 (by decide +kernel)) (
    empty)))))))))
theorem t1103 : Blocks (decode 7 4322210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t873 (by decide +kernel)) (
    each (step 1 65432710 27654310 t927 (by decide +kernel)) (
    each (step 2 65743210 57643210 t960 (by decide +kernel)) (
    each (step 3 67543210 67543210 t963 (by decide +kernel)) (
    each (step 4 57642310 65742310 t963 (by decide +kernel)) (
    each (step 5 76543210 76543210 t965 (by decide +kernel)) (
    each (step 6 76543210 76543210 t966 (by decide +kernel)) (
    each (step 7 75642310 75642310 t966 (by decide +kernel)) (
    empty)))))))))
theorem t1104 : Blocks (decode 7 6322210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t874 (by decide +kernel)) (
    each (step 1 65432710 27654310 t928 (by decide +kernel)) (
    each (step 2 65743210 57643210 t961 (by decide +kernel)) (
    each (step 3 67543210 67543210 t964 (by decide +kernel)) (
    each (step 4 67543210 67543210 t966 (by decide +kernel)) (
    each (step 5 67534210 67534210 t966 (by decide +kernel)) (
    each (step 6 76543210 76543210 t967 (by decide +kernel)) (
    each (step 7 76543210 76543210 t968 (by decide +kernel)) (
    empty)))))))))
theorem t1105 : Blocks (decode 7 3332210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t875 (by decide +kernel)) (
    each (step 1 65432710 27654310 t934 (by decide +kernel)) (
    each (step 2 65473210 47653210 t962 (by decide +kernel)) (
    each (step 3 76543210 76543210 t969 (by decide +kernel)) (
    each (step 4 76543210 76543210 t970 (by decide +kernel)) (
    each (step 5 76543210 76543210 t971 (by decide +kernel)) (
    each (step 6 76453210 76453210 t971 (by decide +kernel)) (
    each (step 7 75463210 74653210 t971 (by decide +kernel)) (
    empty)))))))))
theorem t1106 : Blocks (decode 7 4332210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t876 (by decide +kernel)) (
    each (step 1 65432710 27654310 t935 (by decide +kernel)) (
    each (step 2 65473210 47653210 t963 (by decide +kernel)) (
    each (step 3 67543210 67543210 t970 (by decide +kernel)) (
    each (step 4 76543210 76543210 t972 (by decide +kernel)) (
    each (step 5 76543210 76543210 t973 (by decide +kernel)) (
    each (step 6 76453210 76453210 t973 (by decide +kernel)) (
    each (step 7 75462310 74652310 t977 (by decide +kernel)) (
    empty)))))))))
theorem t1107 : Blocks (decode 7 5332210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t877 (by decide +kernel)) (
    each (step 1 65432710 27654310 t936 (by decide +kernel)) (
    each (step 2 65473210 47653210 t964 (by decide +kernel)) (
    each (step 3 67543210 67543210 t971 (by decide +kernel)) (
    each (step 4 67543210 67543210 t973 (by decide +kernel)) (
    each (step 5 76543210 76543210 t974 (by decide +kernel)) (
    each (step 6 76543210 76543210 t975 (by decide +kernel)) (
    each (step 7 76543210 76543210 t976 (by decide +kernel)) (
    empty)))))))))
theorem t1108 : Blocks (decode 7 5432210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t878 (by decide +kernel)) (
    each (step 1 65432710 27654310 t937 (by decide +kernel)) (
    each (step 2 65473210 47653210 t966 (by decide +kernel)) (
    each (step 3 65743210 57643210 t973 (by decide +kernel)) (
    each (step 4 67543210 67543210 t977 (by decide +kernel)) (
    each (step 5 76543210 76543210 t978 (by decide +kernel)) (
    each (step 6 76543210 76543210 t979 (by decide +kernel)) (
    each (step 7 76543210 76543210 t980 (by decide +kernel)) (
    empty)))))))))
theorem t1109 : Blocks (decode 7 5532210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t879 (by decide +kernel)) (
    each (step 1 65432710 27654310 t938 (by decide +kernel)) (
    each (step 2 65473210 47653210 t967 (by decide +kernel)) (
    each (step 3 65743210 57643210 t974 (by decide +kernel)) (
    each (step 4 65743210 57643210 t978 (by decide +kernel)) (
    each (step 5 76543210 76543210 t981 (by decide +kernel)) (
    each (step 6 76543210 76543210 t982 (by decide +kernel)) (
    each (step 7 75643210 75643210 t982 (by decide +kernel)) (
    empty)))))))))
theorem t1110 : Blocks (decode 7 6532210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t880 (by decide +kernel)) (
    each (step 1 65432710 27654310 t939 (by decide +kernel)) (
    each (step 2 65473210 47653210 t968 (by decide +kernel)) (
    each (step 3 65743210 57643210 t976 (by decide +kernel)) (
    each (step 4 65743210 57643210 t980 (by decide +kernel)) (
    each (step 5 67543210 67543210 t982 (by decide +kernel)) (
    each (step 6 76543210 76543210 t983 (by decide +kernel)) (
    each (step 7 76543210 76543210 t984 (by decide +kernel)) (
    empty)))))))))
theorem t1111 : Blocks (decode 7 3333210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t881 (by decide +kernel)) (
    each (step 1 65432710 27654310 t948 (by decide +kernel)) (
    each (step 2 65437210 37654210 t969 (by decide +kernel)) (
    each (step 3 76543210 76543210 t985 (by decide +kernel)) (
    each (step 4 76543210 76543210 t986 (by decide +kernel)) (
    each (step 5 76534210 76534210 t986 (by decide +kernel)) (
    each (step 6 76435210 76354210 t986 (by decide +kernel)) (
    each (step 7 75436210 73654210 t986 (by decide +kernel)) (
    empty)))))))))
theorem t1112 : Blocks (decode 7 4333210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t882 (by decide +kernel)) (
    each (step 1 65432710 27654310 t949 (by decide +kernel)) (
    each (step 2 65437210 37654210 t971 (by decide +kernel)) (
    each (step 3 67543210 67543210 t986 (by decide +kernel)) (
    each (step 4 76543210 76543210 t987 (by decide +kernel)) (
    each (step 5 76543210 76543210 t988 (by decide +kernel)) (
    each (step 6 76453210 76453210 t988 (by decide +kernel)) (
    each (step 7 76543210 76543210 t989 (by decide +kernel)) (
    empty)))))))))
theorem t1113 : Blocks (decode 7 4433210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t883 (by decide +kernel)) (
    each (step 1 65432710 27654310 t950 (by decide +kernel)) (
    each (step 2 65437210 37654210 t974 (by decide +kernel)) (
    each (step 3 65743210 57643210 t987 (by decide +kernel)) (
    each (step 4 76543210 76543210 t990 (by decide +kernel)) (
    each (step 5 76543210 76543210 t991 (by decide +kernel)) (
    each (step 6 76543210 76543210 t992 (by decide +kernel)) (
    each (step 7 75643210 75643210 t992 (by decide +kernel)) (
    empty)))))))))
theorem t1114 : Blocks (decode 7 5433210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t884 (by decide +kernel)) (
    each (step 1 65432710 27654310 t951 (by decide +kernel)) (
    each (step 2 65437210 37654210 t975 (by decide +kernel)) (
    each (step 3 65743210 57643210 t988 (by decide +kernel)) (
    each (step 4 67543210 67543210 t991 (by decide +kernel)) (
    each (step 5 57634210 65734210 t991 (by decide +kernel)) (
    each (step 6 76543210 76543210 t993 (by decide +kernel)) (
    each (step 7 75634210 75634210 t993 (by decide +kernel)) (
    empty)))))))))
theorem t1115 : Blocks (decode 7 6433210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t885 (by decide +kernel)) (
    each (step 1 65432710 27654310 t952 (by decide +kernel)) (
    each (step 2 65437210 37654210 t976 (by decide +kernel)) (
    each (step 3 65743210 57643210 t989 (by decide +kernel)) (
    each (step 4 67543210 67543210 t992 (by decide +kernel)) (
    each (step 5 67543210 67543210 t993 (by decide +kernel)) (
    each (step 6 76543210 76543210 t994 (by decide +kernel)) (
    each (step 7 76543210 76543210 t995 (by decide +kernel)) (
    empty)))))))))
theorem t1116 : Blocks (decode 7 4443210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t886 (by decide +kernel)) (
    each (step 1 65432710 27654310 t953 (by decide +kernel)) (
    each (step 2 65437210 37654210 t981 (by decide +kernel)) (
    each (step 3 65473210 47653210 t990 (by decide +kernel)) (
    each (step 4 76543210 76543210 t996 (by decide +kernel)) (
    each (step 5 76543210 76543210 t997 (by decide +kernel)) (
    each (step 6 76453210 76453210 t997 (by decide +kernel)) (
    each (step 7 75463210 74653210 t997 (by decide +kernel)) (
    empty)))))))))
theorem t1117 : Blocks (decode 7 5443210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t887 (by decide +kernel)) (
    each (step 1 65432710 27654310 t954 (by decide +kernel)) (
    each (step 2 65437210 37654210 t982 (by decide +kernel)) (
    each (step 3 65473210 47653210 t992 (by decide +kernel)) (
    each (step 4 67543210 67543210 t997 (by decide +kernel)) (
    each (step 5 76543210 76543210 t998 (by decide +kernel)) (
    each (step 6 76543210 76543210 t999 (by decide +kernel)) (
    each (step 7 76543210 76543210 t1000 (by decide +kernel)) (
    empty)))))))))
theorem t1118 : Blocks (decode 7 5543210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t888 (by decide +kernel)) (
    each (step 1 65432710 27654310 t955 (by decide +kernel)) (
    each (step 2 65437210 37654210 t983 (by decide +kernel)) (
    each (step 3 65473210 47653210 t994 (by decide +kernel)) (
    each (step 4 65743210 57643210 t998 (by decide +kernel)) (
    each (step 5 76543210 76543210 t1001 (by decide +kernel)) (
    each (step 6 76543210 76543210 t1002 (by decide +kernel)) (
    each (step 7 75643210 75643210 t1002 (by decide +kernel)) (
    empty)))))))))
theorem t1119 : Blocks (decode 7 6543210) :=
  grow _ (by decide) (
    each (step 0 65432170 17654320 t889 (by decide +kernel)) (
    each (step 1 65432710 27654310 t956 (by decide +kernel)) (
    each (step 2 65437210 37654210 t984 (by decide +kernel)) (
    each (step 3 65473210 47653210 t995 (by decide +kernel)) (
    each (step 4 65743210 57643210 t1000 (by decide +kernel)) (
    each (step 5 67543210 67543210 t1002 (by decide +kernel)) (
    each (step 6 76543210 76543210 t1003 (by decide +kernel)) (
    each (step 7 76543210 76543210 t1004 (by decide +kernel)) (
    empty)))))))))
theorem t1120 : Blocks (decode 6 0) :=
  grow _ (by decide) (
    each (step 0 6543210 6543210 t1005 (by decide +kernel)) (
    each (step 1 6543210 6543210 t1006 (by decide +kernel)) (
    each (step 2 6543201 6543201 t1006 (by decide +kernel)) (
    each (step 3 6543102 6543021 t1006 (by decide +kernel)) (
    each (step 4 6542103 6540321 t1006 (by decide +kernel)) (
    each (step 5 6532104 6504321 t1006 (by decide +kernel)) (
    each (step 6 6432105 6054321 t1006 (by decide +kernel)) (
    empty))))))))
theorem t1121 : Blocks (decode 6 100000) :=
  grow _ (by decide) (
    each (step 0 5643210 5643210 t1006 (by decide +kernel)) (
    each (step 1 6543210 6543210 t1007 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1008 (by decide +kernel)) (
    each (step 3 6543120 6543120 t1008 (by decide +kernel)) (
    each (step 4 6542130 6541320 t1008 (by decide +kernel)) (
    each (step 5 6532140 6514320 t1008 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1009 (by decide +kernel)) (
    empty))))))))
theorem t1122 : Blocks (decode 6 110000) :=
  grow _ (by decide) (
    each (step 0 5463210 4653210 t1007 (by decide +kernel)) (
    each (step 1 6543210 6543210 t1010 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1011 (by decide +kernel)) (
    each (step 3 6543120 6543120 t1011 (by decide +kernel)) (
    each (step 4 6542130 6541320 t1011 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1012 (by decide +kernel)) (
    each (step 6 6453210 6453210 t1012 (by decide +kernel)) (
    empty))))))))
theorem t1123 : Blocks (decode 6 210000) :=
  grow _ (by decide) (
    each (step 0 5463210 4653210 t1008 (by decide +kernel)) (
    each (step 1 5643210 5643210 t1011 (by decide +kernel)) (
    each (step 2 4653201 5463201 t1011 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1013 (by decide +kernel)) (
    each (step 4 6542310 6542310 t1013 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1014 (by decide +kernel)) (
    each (step 6 6453201 6453201 t1014 (by decide +kernel)) (
    empty))))))))
theorem t1124 : Blocks (decode 6 510000) :=
  grow _ (by decide) (
    each (step 0 5463210 4653210 t1009 (by decide +kernel)) (
    each (step 1 5643210 5643210 t1012 (by decide +kernel)) (
    each (step 2 5643210 5643210 t1014 (by decide +kernel)) (
    each (step 3 5643120 5643120 t1014 (by decide +kernel)) (
    each (step 4 5642130 5641320 t1014 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1015 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1016 (by decide +kernel)) (
    empty))))))))
theorem t1125 : Blocks (decode 6 111000) :=
  grow _ (by decide) (
    each (step 0 5436210 3654210 t1010 (by decide +kernel)) (
    each (step 1 6543210 6543210 t1017 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1018 (by decide +kernel)) (
    each (step 3 6543120 6543120 t1018 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1019 (by decide +kernel)) (
    each (step 5 6534210 6534210 t1019 (by decide +kernel)) (
    each (step 6 6435210 6354210 t1019 (by decide +kernel)) (
    empty))))))))
theorem t1126 : Blocks (decode 6 211000) :=
  grow _ (by decide) (
    each (step 0 5436210 3654210 t1011 (by decide +kernel)) (
    each (step 1 5643210 5643210 t1018 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1020 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1021 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1022 (by decide +kernel)) (
    each (step 5 6534210 6534210 t1022 (by decide +kernel)) (
    each (step 6 6435201 6354201 t1026 (by decide +kernel)) (
    empty))))))))
theorem t1127 : Blocks (decode 6 411000) :=
  grow _ (by decide) (
    each (step 0 5436210 3654210 t1012 (by decide +kernel)) (
    each (step 1 5643210 5643210 t1019 (by decide +kernel)) (
    each (step 2 5643210 5643210 t1022 (by decide +kernel)) (
    each (step 3 5643120 5643120 t1022 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1023 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1024 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1025 (by decide +kernel)) (
    empty))))))))
theorem t1128 : Blocks (decode 6 321000) :=
  grow _ (by decide) (
    each (step 0 5436210 3654210 t1013 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1021 (by decide +kernel)) (
    each (step 2 5364201 4635201 t1021 (by decide +kernel)) (
    each (step 3 4365102 4365021 t1021 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1027 (by decide +kernel)) (
    each (step 5 6534201 6534201 t1027 (by decide +kernel)) (
    each (step 6 6435102 6354021 t1027 (by decide +kernel)) (
    empty))))))))
theorem t1129 : Blocks (decode 6 421000) :=
  grow _ (by decide) (
    each (step 0 5436210 3654210 t1014 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1022 (by decide +kernel)) (
    each (step 2 5643210 5643210 t1026 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1027 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1028 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1029 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1030 (by decide +kernel)) (
    empty))))))))
theorem t1130 : Blocks (decode 6 441000) :=
  grow _ (by decide) (
    each (step 0 5436210 3654210 t1015 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1023 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1028 (by decide +kernel)) (
    each (step 3 5463120 4653120 t1028 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1031 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1032 (by decide +kernel)) (
    each (step 6 6453210 6453210 t1032 (by decide +kernel)) (
    empty))))))))
theorem t1131 : Blocks (decode 6 541000) :=
  grow _ (by decide) (
    each (step 0 5436210 3654210 t1016 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1025 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1030 (by decide +kernel)) (
    each (step 3 5463120 4653120 t1030 (by decide +kernel)) (
    each (step 4 5643210 5643210 t1032 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1033 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1034 (by decide +kernel)) (
    empty))))))))
theorem t1132 : Blocks (decode 6 111100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1017 (by decide +kernel)) (
    each (step 1 6543210 6543210 t1035 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1036 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1037 (by decide +kernel)) (
    each (step 4 6542310 6542310 t1037 (by decide +kernel)) (
    each (step 5 6532410 6524310 t1037 (by decide +kernel)) (
    each (step 6 6432510 6254310 t1037 (by decide +kernel)) (
    empty))))))))
theorem t1133 : Blocks (decode 6 211100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1018 (by decide +kernel)) (
    each (step 1 5643210 5643210 t1036 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1038 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1039 (by decide +kernel)) (
    each (step 4 6542310 6542310 t1039 (by decide +kernel)) (
    each (step 5 6532410 6524310 t1039 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1040 (by decide +kernel)) (
    empty))))))))
theorem t1134 : Blocks (decode 6 311100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1019 (by decide +kernel)) (
    each (step 1 5643210 5643210 t1037 (by decide +kernel)) (
    each (step 2 5643210 5643210 t1039 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1041 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1042 (by decide +kernel)) (
    each (step 5 6534210 6534210 t1042 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1043 (by decide +kernel)) (
    empty))))))))
theorem t1135 : Blocks (decode 6 221100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1020 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1038 (by decide +kernel)) (
    each (step 2 3265401 4326501 t1038 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1044 (by decide +kernel)) (
    each (step 4 6542310 6542310 t1044 (by decide +kernel)) (
    each (step 5 6325401 6325401 t1044 (by decide +kernel)) (
    each (step 6 6324501 6235401 t1044 (by decide +kernel)) (
    empty))))))))
theorem t1136 : Blocks (decode 6 321100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1022 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1039 (by decide +kernel)) (
    each (step 2 5643210 5643210 t1044 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1045 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1046 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1047 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1048 (by decide +kernel)) (
    empty))))))))
theorem t1137 : Blocks (decode 6 331100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1023 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1041 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1045 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1049 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1050 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1051 (by decide +kernel)) (
    each (step 6 6453210 6453210 t1051 (by decide +kernel)) (
    empty))))))))
theorem t1138 : Blocks (decode 6 431100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1024 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1042 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1046 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1050 (by decide +kernel)) (
    each (step 4 4652310 5462310 t1050 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1052 (by decide +kernel)) (
    each (step 6 6452310 6452310 t1052 (by decide +kernel)) (
    empty))))))))
theorem t1139 : Blocks (decode 6 531100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1025 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1043 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1048 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1051 (by decide +kernel)) (
    each (step 4 5643210 5643210 t1052 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1053 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1054 (by decide +kernel)) (
    empty))))))))
theorem t1140 : Blocks (decode 6 322100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1026 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1044 (by decide +kernel)) (
    each (step 2 5264301 4632501 t1040 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1055 (by decide +kernel)) (
    each (step 4 5624301 5632401 t1047 (by decide +kernel)) (
    each (step 5 5623401 5623401 t1047 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1056 (by decide +kernel)) (
    empty))))))))
theorem t1141 : Blocks (decode 6 332100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1028 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1045 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1055 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1057 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1058 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1059 (by decide +kernel)) (
    each (step 6 6453210 6453210 t1059 (by decide +kernel)) (
    empty))))))))
theorem t1142 : Blocks (decode 6 432100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1029 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1047 (by decide +kernel)) (
    each (step 2 4526301 3562401 t1047 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1058 (by decide +kernel)) (
    each (step 4 4652301 5462301 t1058 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1060 (by decide +kernel)) (
    each (step 6 6452301 6452301 t1060 (by decide +kernel)) (
    empty))))))))
theorem t1143 : Blocks (decode 6 532100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1030 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1048 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1056 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1059 (by decide +kernel)) (
    each (step 4 5643210 5643210 t1060 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1061 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1062 (by decide +kernel)) (
    empty))))))))
theorem t1144 : Blocks (decode 6 333100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1031 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1049 (by decide +kernel)) (
    each (step 2 5436210 3654210 t1057 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1063 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1064 (by decide +kernel)) (
    each (step 5 6534210 6534210 t1064 (by decide +kernel)) (
    each (step 6 6435210 6354210 t1064 (by decide +kernel)) (
    empty))))))))
theorem t1145 : Blocks (decode 6 433100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1032 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1051 (by decide +kernel)) (
    each (step 2 5436210 3654210 t1059 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1064 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1065 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1066 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1067 (by decide +kernel)) (
    empty))))))))
theorem t1146 : Blocks (decode 6 443100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1033 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1053 (by decide +kernel)) (
    each (step 2 5436210 3654210 t1061 (by decide +kernel)) (
    each (step 3 5463210 4653210 t1065 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1068 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1069 (by decide +kernel)) (
    each (step 6 6453210 6453210 t1069 (by decide +kernel)) (
    empty))))))))
theorem t1147 : Blocks (decode 6 543100) :=
  grow _ (by decide) (
    each (step 0 5432610 2654310 t1034 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1054 (by decide +kernel)) (
    each (step 2 5436210 3654210 t1062 (by decide +kernel)) (
    each (step 3 5463210 4653210 t1067 (by decide +kernel)) (
    each (step 4 5643210 5643210 t1069 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1070 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1071 (by decide +kernel)) (
    empty))))))))
theorem t1148 : Blocks (decode 6 111110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1035 (by decide +kernel)) (
    each (step 1 6543210 6543210 t1072 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1073 (by decide +kernel)) (
    each (step 3 6543120 6543120 t1073 (by decide +kernel)) (
    each (step 4 6542130 6541320 t1073 (by decide +kernel)) (
    each (step 5 6532140 6514320 t1073 (by decide +kernel)) (
    each (step 6 6432150 6154320 t1073 (by decide +kernel)) (
    empty))))))))
theorem t1149 : Blocks (decode 6 211110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1037 (by decide +kernel)) (
    each (step 1 5643210 5643210 t1073 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1074 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1075 (by decide +kernel)) (
    each (step 4 6542310 6542310 t1075 (by decide +kernel)) (
    each (step 5 6532410 6524310 t1075 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1076 (by decide +kernel)) (
    empty))))))))
theorem t1150 : Blocks (decode 6 221110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1041 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1074 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1077 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1078 (by decide +kernel)) (
    each (step 4 6542310 6542310 t1078 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1079 (by decide +kernel)) (
    each (step 6 6453210 6453210 t1079 (by decide +kernel)) (
    empty))))))))
theorem t1151 : Blocks (decode 6 321110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1042 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1075 (by decide +kernel)) (
    each (step 2 5643210 5643210 t1078 (by decide +kernel)) (
    each (step 3 4653120 5463120 t1078 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1080 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1081 (by decide +kernel)) (
    each (step 6 6453120 6453120 t1081 (by decide +kernel)) (
    empty))))))))
theorem t1152 : Blocks (decode 6 521110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1043 (by decide +kernel)) (
    each (step 1 5463210 4653210 t1076 (by decide +kernel)) (
    each (step 2 5643210 5643210 t1079 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1081 (by decide +kernel)) (
    each (step 4 5642310 5642310 t1081 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1082 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1083 (by decide +kernel)) (
    empty))))))))
theorem t1153 : Blocks (decode 6 222110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1049 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1077 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1084 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1085 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1086 (by decide +kernel)) (
    each (step 5 6534210 6534210 t1086 (by decide +kernel)) (
    each (step 6 6435210 6354210 t1086 (by decide +kernel)) (
    empty))))))))
theorem t1154 : Blocks (decode 6 322110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1050 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1078 (by decide +kernel)) (
    each (step 2 5643210 5643210 t1085 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1087 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1088 (by decide +kernel)) (
    each (step 5 6534210 6534210 t1088 (by decide +kernel)) (
    each (step 6 6435120 6354120 t1092 (by decide +kernel)) (
    empty))))))))
theorem t1155 : Blocks (decode 6 422110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1051 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1079 (by decide +kernel)) (
    each (step 2 5643210 5643210 t1086 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1088 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1089 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1090 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1091 (by decide +kernel)) (
    empty))))))))
theorem t1156 : Blocks (decode 6 432110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1052 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1081 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1088 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1092 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1093 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1094 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1095 (by decide +kernel)) (
    empty))))))))
theorem t1157 : Blocks (decode 6 442110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1053 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1082 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1089 (by decide +kernel)) (
    each (step 3 5463210 4653210 t1093 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1096 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1097 (by decide +kernel)) (
    each (step 6 6453210 6453210 t1097 (by decide +kernel)) (
    empty))))))))
theorem t1158 : Blocks (decode 6 542110) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1054 (by decide +kernel)) (
    each (step 1 5436210 3654210 t1083 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1091 (by decide +kernel)) (
    each (step 3 5463210 4653210 t1095 (by decide +kernel)) (
    each (step 4 5643210 5643210 t1097 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1098 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1099 (by decide +kernel)) (
    empty))))))))
theorem t1159 : Blocks (decode 6 222210) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1063 (by decide +kernel)) (
    each (step 1 5432610 2654310 t1084 (by decide +kernel)) (
    each (step 2 6543210 6543210 t1100 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1101 (by decide +kernel)) (
    each (step 4 6542310 6542310 t1101 (by decide +kernel)) (
    each (step 5 6532410 6524310 t1101 (by decide +kernel)) (
    each (step 6 6432510 6254310 t1101 (by decide +kernel)) (
    empty))))))))
theorem t1160 : Blocks (decode 6 322210) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1064 (by decide +kernel)) (
    each (step 1 5432610 2654310 t1086 (by decide +kernel)) (
    each (step 2 5643210 5643210 t1101 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1102 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1103 (by decide +kernel)) (
    each (step 5 6534210 6534210 t1103 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1104 (by decide +kernel)) (
    empty))))))))
theorem t1161 : Blocks (decode 6 332210) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1065 (by decide +kernel)) (
    each (step 1 5432610 2654310 t1089 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1102 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1105 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1106 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1107 (by decide +kernel)) (
    each (step 6 6453210 6453210 t1107 (by decide +kernel)) (
    empty))))))))
theorem t1162 : Blocks (decode 6 432210) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1066 (by decide +kernel)) (
    each (step 1 5432610 2654310 t1090 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1103 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1106 (by decide +kernel)) (
    each (step 4 4652310 5462310 t1106 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1108 (by decide +kernel)) (
    each (step 6 6452310 6452310 t1108 (by decide +kernel)) (
    empty))))))))
theorem t1163 : Blocks (decode 6 532210) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1067 (by decide +kernel)) (
    each (step 1 5432610 2654310 t1091 (by decide +kernel)) (
    each (step 2 5463210 4653210 t1104 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1107 (by decide +kernel)) (
    each (step 4 5643210 5643210 t1108 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1109 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1110 (by decide +kernel)) (
    empty))))))))
theorem t1164 : Blocks (decode 6 333210) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1068 (by decide +kernel)) (
    each (step 1 5432610 2654310 t1096 (by decide +kernel)) (
    each (step 2 5436210 3654210 t1105 (by decide +kernel)) (
    each (step 3 6543210 6543210 t1111 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1112 (by decide +kernel)) (
    each (step 5 6534210 6534210 t1112 (by decide +kernel)) (
    each (step 6 6435210 6354210 t1112 (by decide +kernel)) (
    empty))))))))
theorem t1165 : Blocks (decode 6 433210) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1069 (by decide +kernel)) (
    each (step 1 5432610 2654310 t1097 (by decide +kernel)) (
    each (step 2 5436210 3654210 t1107 (by decide +kernel)) (
    each (step 3 5643210 5643210 t1112 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1113 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1114 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1115 (by decide +kernel)) (
    empty))))))))
theorem t1166 : Blocks (decode 6 443210) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1070 (by decide +kernel)) (
    each (step 1 5432610 2654310 t1098 (by decide +kernel)) (
    each (step 2 5436210 3654210 t1109 (by decide +kernel)) (
    each (step 3 5463210 4653210 t1113 (by decide +kernel)) (
    each (step 4 6543210 6543210 t1116 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1117 (by decide +kernel)) (
    each (step 6 6453210 6453210 t1117 (by decide +kernel)) (
    empty))))))))
theorem t1167 : Blocks (decode 6 543210) :=
  grow _ (by decide) (
    each (step 0 5432160 1654320 t1071 (by decide +kernel)) (
    each (step 1 5432610 2654310 t1099 (by decide +kernel)) (
    each (step 2 5436210 3654210 t1110 (by decide +kernel)) (
    each (step 3 5463210 4653210 t1115 (by decide +kernel)) (
    each (step 4 5643210 5643210 t1117 (by decide +kernel)) (
    each (step 5 6543210 6543210 t1118 (by decide +kernel)) (
    each (step 6 6543210 6543210 t1119 (by decide +kernel)) (
    empty))))))))
theorem t1168 : Blocks (decode 5 0) :=
  grow _ (by decide) (
    each (step 0 543210 543210 t1120 (by decide +kernel)) (
    each (step 1 543210 543210 t1121 (by decide +kernel)) (
    each (step 2 543201 543201 t1121 (by decide +kernel)) (
    each (step 3 543102 543021 t1121 (by decide +kernel)) (
    each (step 4 542103 540321 t1121 (by decide +kernel)) (
    each (step 5 532104 504321 t1121 (by decide +kernel)) (
    empty)))))))
theorem t1169 : Blocks (decode 5 10000) :=
  grow _ (by decide) (
    each (step 0 453210 453210 t1121 (by decide +kernel)) (
    each (step 1 543210 543210 t1122 (by decide +kernel)) (
    each (step 2 543210 543210 t1123 (by decide +kernel)) (
    each (step 3 543120 543120 t1123 (by decide +kernel)) (
    each (step 4 542130 541320 t1123 (by decide +kernel)) (
    each (step 5 543210 543210 t1124 (by decide +kernel)) (
    empty)))))))
theorem t1170 : Blocks (decode 5 11000) :=
  grow _ (by decide) (
    each (step 0 435210 354210 t1122 (by decide +kernel)) (
    each (step 1 543210 543210 t1125 (by decide +kernel)) (
    each (step 2 543210 543210 t1126 (by decide +kernel)) (
    each (step 3 543120 543120 t1126 (by decide +kernel)) (
    each (step 4 543210 543210 t1127 (by decide +kernel)) (
    each (step 5 534210 534210 t1127 (by decide +kernel)) (
    empty)))))))
theorem t1171 : Blocks (decode 5 21000) :=
  grow _ (by decide) (
    each (step 0 435210 354210 t1123 (by decide +kernel)) (
    each (step 1 453210 453210 t1126 (by decide +kernel)) (
    each (step 2 354201 435201 t1126 (by decide +kernel)) (
    each (step 3 543210 543210 t1128 (by decide +kernel)) (
    each (step 4 543210 543210 t1129 (by decide +kernel)) (
    each (step 5 534201 534201 t1129 (by decide +kernel)) (
    empty)))))))
theorem t1172 : Blocks (decode 5 41000) :=
  grow _ (by decide) (
    each (step 0 435210 354210 t1124 (by decide +kernel)) (
    each (step 1 453210 453210 t1127 (by decide +kernel)) (
    each (step 2 453210 453210 t1129 (by decide +kernel)) (
    each (step 3 453120 453120 t1129 (by decide +kernel)) (
    each (step 4 543210 543210 t1130 (by decide +kernel)) (
    each (step 5 543210 543210 t1131 (by decide +kernel)) (
    empty)))))))
theorem t1173 : Blocks (decode 5 11100) :=
  grow _ (by decide) (
    each (step 0 432510 254310 t1125 (by decide +kernel)) (
    each (step 1 543210 543210 t1132 (by decide +kernel)) (
    each (step 2 543210 543210 t1133 (by decide +kernel)) (
    each (step 3 543210 543210 t1134 (by decide +kernel)) (
    each (step 4 542310 542310 t1134 (by decide +kernel)) (
    each (step 5 532410 524310 t1134 (by decide +kernel)) (
    empty)))))))
theorem t1174 : Blocks (decode 5 21100) :=
  grow _ (by decide) (
    each (step 0 432510 254310 t1126 (by decide +kernel)) (
    each (step 1 453210 453210 t1133 (by decide +kernel)) (
    each (step 2 543210 543210 t1135 (by decide +kernel)) (
    each (step 3 543210 543210 t1136 (by decide +kernel)) (
    each (step 4 542310 542310 t1136 (by decide +kernel)) (
    each (step 5 532401 524301 t1140 (by decide +kernel)) (
    empty)))))))
theorem t1175 : Blocks (decode 5 31100) :=
  grow _ (by decide) (
    each (step 0 432510 254310 t1127 (by decide +kernel)) (
    each (step 1 453210 453210 t1134 (by decide +kernel)) (
    each (step 2 453210 453210 t1136 (by decide +kernel)) (
    each (step 3 543210 543210 t1137 (by decide +kernel)) (
    each (step 4 543210 543210 t1138 (by decide +kernel)) (
    each (step 5 543210 543210 t1139 (by decide +kernel)) (
    empty)))))))
theorem t1176 : Blocks (decode 5 32100) :=
  grow _ (by decide) (
    each (step 0 432510 254310 t1129 (by decide +kernel)) (
    each (step 1 435210 354210 t1136 (by decide +kernel)) (
    each (step 2 453210 453210 t1140 (by decide +kernel)) (
    each (step 3 543210 543210 t1141 (by decide +kernel)) (
    each (step 4 543210 543210 t1142 (by decide +kernel)) (
    each (step 5 543210 543210 t1143 (by decide +kernel)) (
    empty)))))))
theorem t1177 : Blocks (decode 5 33100) :=
  grow _ (by decide) (
    each (step 0 432510 254310 t1130 (by decide +kernel)) (
    each (step 1 435210 354210 t1137 (by decide +kernel)) (
    each (step 2 435210 354210 t1141 (by decide +kernel)) (
    each (step 3 543210 543210 t1144 (by decide +kernel)) (
    each (step 4 543210 543210 t1145 (by decide +kernel)) (
    each (step 5 534210 534210 t1145 (by decide +kernel)) (
    empty)))))))
theorem t1178 : Blocks (decode 5 43100) :=
  grow _ (by decide) (
    each (step 0 432510 254310 t1131 (by decide +kernel)) (
    each (step 1 435210 354210 t1139 (by decide +kernel)) (
    each (step 2 435210 354210 t1143 (by decide +kernel)) (
    each (step 3 453210 453210 t1145 (by decide +kernel)) (
    each (step 4 543210 543210 t1146 (by decide +kernel)) (
    each (step 5 543210 543210 t1147 (by decide +kernel)) (
    empty)))))))
theorem t1179 : Blocks (decode 5 11110) :=
  grow _ (by decide) (
    each (step 0 432150 154320 t1132 (by decide +kernel)) (
    each (step 1 543210 543210 t1148 (by decide +kernel)) (
    each (step 2 543210 543210 t1149 (by decide +kernel)) (
    each (step 3 543120 543120 t1149 (by decide +kernel)) (
    each (step 4 542130 541320 t1149 (by decide +kernel)) (
    each (step 5 532140 514320 t1149 (by decide +kernel)) (
    empty)))))))
theorem t1180 : Blocks (decode 5 21110) :=
  grow _ (by decide) (
    each (step 0 432150 154320 t1134 (by decide +kernel)) (
    each (step 1 453210 453210 t1149 (by decide +kernel)) (
    each (step 2 543210 543210 t1150 (by decide +kernel)) (
    each (step 3 543210 543210 t1151 (by decide +kernel)) (
    each (step 4 542310 542310 t1151 (by decide +kernel)) (
    each (step 5 543210 543210 t1152 (by decide +kernel)) (
    empty)))))))
theorem t1181 : Blocks (decode 5 22110) :=
  grow _ (by decide) (
    each (step 0 432150 154320 t1137 (by decide +kernel)) (
    each (step 1 435210 354210 t1150 (by decide +kernel)) (
    each (step 2 543210 543210 t1153 (by decide +kernel)) (
    each (step 3 543210 543210 t1154 (by decide +kernel)) (
    each (step 4 543210 543210 t1155 (by decide +kernel)) (
    each (step 5 534210 534210 t1155 (by decide +kernel)) (
    empty)))))))
theorem t1182 : Blocks (decode 5 32110) :=
  grow _ (by decide) (
    each (step 0 432150 154320 t1138 (by decide +kernel)) (
    each (step 1 435210 354210 t1151 (by decide +kernel)) (
    each (step 2 453210 453210 t1154 (by decide +kernel)) (
    each (step 3 354120 435120 t1154 (by decide +kernel)) (
    each (step 4 543210 543210 t1156 (by decide +kernel)) (
    each (step 5 534120 534120 t1156 (by decide +kernel)) (
    empty)))))))
theorem t1183 : Blocks (decode 5 42110) :=
  grow _ (by decide) (
    each (step 0 432150 154320 t1139 (by decide +kernel)) (
    each (step 1 435210 354210 t1152 (by decide +kernel)) (
    each (step 2 453210 453210 t1155 (by decide +kernel)) (
    each (step 3 453210 453210 t1156 (by decide +kernel)) (
    each (step 4 543210 543210 t1157 (by decide +kernel)) (
    each (step 5 543210 543210 t1158 (by decide +kernel)) (
    empty)))))))
theorem t1184 : Blocks (decode 5 22210) :=
  grow _ (by decide) (
    each (step 0 432150 154320 t1144 (by decide +kernel)) (
    each (step 1 432510 254310 t1153 (by decide +kernel)) (
    each (step 2 543210 543210 t1159 (by decide +kernel)) (
    each (step 3 543210 543210 t1160 (by decide +kernel)) (
    each (step 4 542310 542310 t1160 (by decide +kernel)) (
    each (step 5 532410 524310 t1160 (by decide +kernel)) (
    empty)))))))
theorem t1185 : Blocks (decode 5 32210) :=
  grow _ (by decide) (
    each (step 0 432150 154320 t1145 (by decide +kernel)) (
    each (step 1 432510 254310 t1155 (by decide +kernel)) (
    each (step 2 453210 453210 t1160 (by decide +kernel)) (
    each (step 3 543210 543210 t1161 (by decide +kernel)) (
    each (step 4 543210 543210 t1162 (by decide +kernel)) (
    each (step 5 543210 543210 t1163 (by decide +kernel)) (
    empty)))))))
theorem t1186 : Blocks (decode 5 33210) :=
  grow _ (by decide) (
    each (step 0 432150 154320 t1146 (by decide +kernel)) (
    each (step 1 432510 254310 t1157 (by decide +kernel)) (
    each (step 2 435210 354210 t1161 (by decide +kernel)) (
    each (step 3 543210 543210 t1164 (by decide +kernel)) (
    each (step 4 543210 543210 t1165 (by decide +kernel)) (
    each (step 5 534210 534210 t1165 (by decide +kernel)) (
    empty)))))))
theorem t1187 : Blocks (decode 5 43210) :=
  grow _ (by decide) (
    each (step 0 432150 154320 t1147 (by decide +kernel)) (
    each (step 1 432510 254310 t1158 (by decide +kernel)) (
    each (step 2 435210 354210 t1163 (by decide +kernel)) (
    each (step 3 453210 453210 t1165 (by decide +kernel)) (
    each (step 4 543210 543210 t1166 (by decide +kernel)) (
    each (step 5 543210 543210 t1167 (by decide +kernel)) (
    empty)))))))
theorem t1188 : Blocks (decode 4 0) :=
  grow _ (by decide) (
    each (step 0 43210 43210 t1168 (by decide +kernel)) (
    each (step 1 43210 43210 t1169 (by decide +kernel)) (
    each (step 2 43201 43201 t1169 (by decide +kernel)) (
    each (step 3 43102 43021 t1169 (by decide +kernel)) (
    each (step 4 42103 40321 t1169 (by decide +kernel)) (
    empty))))))
theorem t1189 : Blocks (decode 4 1000) :=
  grow _ (by decide) (
    each (step 0 34210 34210 t1169 (by decide +kernel)) (
    each (step 1 43210 43210 t1170 (by decide +kernel)) (
    each (step 2 43210 43210 t1171 (by decide +kernel)) (
    each (step 3 43120 43120 t1171 (by decide +kernel)) (
    each (step 4 43210 43210 t1172 (by decide +kernel)) (
    empty))))))
theorem t1190 : Blocks (decode 4 1100) :=
  grow _ (by decide) (
    each (step 0 32410 24310 t1170 (by decide +kernel)) (
    each (step 1 43210 43210 t1173 (by decide +kernel)) (
    each (step 2 43210 43210 t1174 (by decide +kernel)) (
    each (step 3 43210 43210 t1175 (by decide +kernel)) (
    each (step 4 42310 42310 t1175 (by decide +kernel)) (
    empty))))))
theorem t1191 : Blocks (decode 4 2100) :=
  grow _ (by decide) (
    each (step 0 32410 24310 t1171 (by decide +kernel)) (
    each (step 1 34210 34210 t1174 (by decide +kernel)) (
    each (step 2 24301 32401 t1174 (by decide +kernel)) (
    each (step 3 43210 43210 t1176 (by decide +kernel)) (
    each (step 4 42301 42301 t1176 (by decide +kernel)) (
    empty))))))
theorem t1192 : Blocks (decode 4 3100) :=
  grow _ (by decide) (
    each (step 0 32410 24310 t1172 (by decide +kernel)) (
    each (step 1 34210 34210 t1175 (by decide +kernel)) (
    each (step 2 34210 34210 t1176 (by decide +kernel)) (
    each (step 3 43210 43210 t1177 (by decide +kernel)) (
    each (step 4 43210 43210 t1178 (by decide +kernel)) (
    empty))))))
theorem t1193 : Blocks (decode 4 1110) :=
  grow _ (by decide) (
    each (step 0 32140 14320 t1173 (by decide +kernel)) (
    each (step 1 43210 43210 t1179 (by decide +kernel)) (
    each (step 2 43210 43210 t1180 (by decide +kernel)) (
    each (step 3 43120 43120 t1180 (by decide +kernel)) (
    each (step 4 42130 41320 t1180 (by decide +kernel)) (
    empty))))))
theorem t1194 : Blocks (decode 4 2110) :=
  grow _ (by decide) (
    each (step 0 32140 14320 t1175 (by decide +kernel)) (
    each (step 1 34210 34210 t1180 (by decide +kernel)) (
    each (step 2 43210 43210 t1181 (by decide +kernel)) (
    each (step 3 43210 43210 t1182 (by decide +kernel)) (
    each (step 4 43210 43210 t1183 (by decide +kernel)) (
    empty))))))
theorem t1195 : Blocks (decode 4 2210) :=
  grow _ (by decide) (
    each (step 0 32140 14320 t1177 (by decide +kernel)) (
    each (step 1 32410 24310 t1181 (by decide +kernel)) (
    each (step 2 43210 43210 t1184 (by decide +kernel)) (
    each (step 3 43210 43210 t1185 (by decide +kernel)) (
    each (step 4 42310 42310 t1185 (by decide +kernel)) (
    empty))))))
theorem t1196 : Blocks (decode 4 3210) :=
  grow _ (by decide) (
    each (step 0 32140 14320 t1178 (by decide +kernel)) (
    each (step 1 32410 24310 t1183 (by decide +kernel)) (
    each (step 2 34210 34210 t1185 (by decide +kernel)) (
    each (step 3 43210 43210 t1186 (by decide +kernel)) (
    each (step 4 43210 43210 t1187 (by decide +kernel)) (
    empty))))))
theorem t1197 : Blocks (decode 3 0) :=
  grow _ (by decide) (
    each (step 0 3210 3210 t1188 (by decide +kernel)) (
    each (step 1 3210 3210 t1189 (by decide +kernel)) (
    each (step 2 3201 3201 t1189 (by decide +kernel)) (
    each (step 3 3102 3021 t1189 (by decide +kernel)) (
    empty)))))
theorem t1198 : Blocks (decode 3 100) :=
  grow _ (by decide) (
    each (step 0 2310 2310 t1189 (by decide +kernel)) (
    each (step 1 3210 3210 t1190 (by decide +kernel)) (
    each (step 2 3210 3210 t1191 (by decide +kernel)) (
    each (step 3 3210 3210 t1192 (by decide +kernel)) (
    empty)))))
theorem t1199 : Blocks (decode 3 110) :=
  grow _ (by decide) (
    each (step 0 2130 1320 t1190 (by decide +kernel)) (
    each (step 1 3210 3210 t1193 (by decide +kernel)) (
    each (step 2 3210 3210 t1194 (by decide +kernel)) (
    each (step 3 3120 3120 t1194 (by decide +kernel)) (
    empty)))))
theorem t1200 : Blocks (decode 3 210) :=
  grow _ (by decide) (
    each (step 0 2130 1320 t1192 (by decide +kernel)) (
    each (step 1 2310 2310 t1194 (by decide +kernel)) (
    each (step 2 3210 3210 t1195 (by decide +kernel)) (
    each (step 3 3210 3210 t1196 (by decide +kernel)) (
    empty)))))
theorem t1201 : Blocks (decode 2 0) :=
  grow _ (by decide) (
    each (step 0 210 210 t1197 (by decide +kernel)) (
    each (step 1 210 210 t1198 (by decide +kernel)) (
    each (step 2 201 201 t1198 (by decide +kernel)) (
    empty))))
theorem t1202 : Blocks (decode 2 10) :=
  grow _ (by decide) (
    each (step 0 120 120 t1198 (by decide +kernel)) (
    each (step 1 210 210 t1199 (by decide +kernel)) (
    each (step 2 210 210 t1200 (by decide +kernel)) (
    empty))))
theorem t1203 : Blocks (decode 1 0) :=
  grow _ (by decide) (
    each (step 0 10 10 t1201 (by decide +kernel)) (
    each (step 1 10 10 t1202 (by decide +kernel)) (
    empty)))
theorem t1204 : Blocks (decode 0 0) :=
  grow _ (by decide) (
    each (step 0 0 0 t1203 (by decide +kernel)) (
    empty))
theorem impossible : Blocks (decode 0 0) := t1204
end SimplexNine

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
