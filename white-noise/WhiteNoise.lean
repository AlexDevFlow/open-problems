import Mathlib
/-! A counterexample at noise 1 - 1/√2, in the three-qubit M³ family. -/
namespace WhiteNoise
open Matrix Complex
open scoped Matrix Kronecker ComplexOrder
noncomputable section
set_option maxHeartbeats 1500000

abbrev Bit := Fin 2
abbrev Idx := Bit × Bit × Bit
abbrev Q := Matrix Bit Bit ℂ
abbrev M := Matrix Idx Idx ℂ
abbrev Vec := Bit → ℂ

def pt (k : Fin 3) (A : M) : M := Matrix.of fun i j =>
  if k = 0 then A (j.1,i.2) (i.1,j.2)
  else if k = 1 then A (i.1,j.2.1,i.2.2) (j.1,i.2.1,j.2.2)
  else A (i.1,i.2.1,j.2.2) (j.1,j.2.1,i.2.2)

def ket (a : Vec) : Q := vecMulVec a (star a)
def unitVec (a : Vec) : Prop := ∑ i, ‖a i‖ ^ 2 = 1
def product (a b c : Vec) : M := ket a ⊗ₖ (ket b ⊗ₖ ket c)
def FullySeparable (A : M) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (a b c : Fin n → Vec),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, unitVec (a i) ∧ unitVec (b i) ∧ unitVec (c i)) ∧
    A = ∑ i, (p i : ℂ) • product (a i) (b i) (c i)

def mix (A : M) (l : ℝ) : M := ((1-l : ℝ) : ℂ) • A + ((l : ℂ)/8) • (1 : M)
def PPT (A : M) : Prop := A.PosSemidef ∧ A.trace = 1 ∧ ∀ k, (pt k A).PosSemidef

def X : Q := !![0,1;1,0]
def Y : Q := !![0,-I;I,0]
def Z : Q := !![1,0;0,-1]
def cube (A : Q) : M := A ⊗ₖ (A ⊗ₖ A)
def W : M := cube X + cube Y + cube Z
def W' : M := cube X - cube Y + cube Z
def t : ℝ := 1/Real.sqrt 3
def proj (A : M) : M := (1/2 : ℂ) • (1 + (t : ℂ) • A)
def rho : M := (1/4 : ℂ) • proj W

lemma cube_mul (A B : Q) : cube A * cube B = cube (A*B) := by
  simp only [cube, mul_kronecker_mul]
lemma cube_neg (A : Q) : cube (-A) = -cube A := by
  ext i j
  simp [cube,kroneckerMap_apply]
lemma cube_one : cube 1 = 1 := by simp only [cube, one_kronecker_one]
lemma cube_star (A : Q) : (cube A)ᴴ = cube Aᴴ := by
  simp only [cube, conjTranspose_kronecker]
lemma props :
    Wᴴ = W ∧ W'ᴴ = W' ∧ W.trace = 0 ∧
    W * W = (3:ℂ) • (1:M) ∧ W' * W' = (3:ℂ) • (1:M) := by
  have xx : X * X = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [X,mul_apply,Fin.sum_univ_two,one_apply]
  have yy : Y * Y = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y,mul_apply,Fin.sum_univ_two,one_apply]
  have zz : Z * Z = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Z,mul_apply,Fin.sum_univ_two,one_apply]
  have yx : Y * X = -(X*Y) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [X,Y,mul_apply,Fin.sum_univ_two]
  have zx : Z * X = -(X*Z) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [X,Z,mul_apply,Fin.sum_univ_two]
  have zy : Z * Y = -(Y*Z) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Y,Z,mul_apply,Fin.sum_univ_two]
  have xs : Xᴴ = X := by ext i j; fin_cases i <;> fin_cases j <;> simp [X]
  have ys : Yᴴ = Y := by ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have zs : Zᴴ = Z := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [W,conjTranspose_add,cube_star,xs,ys,zs]
  · simp only [W',conjTranspose_add,conjTranspose_sub,cube_star,xs,ys,zs]
  · simp only [W,cube,trace_add,trace_kronecker]
    simp [X,Y,Z,trace,Fin.sum_univ_two]
  all_goals
    simp only [W,W',add_mul,mul_add,sub_mul,mul_sub,cube_mul,xx,yy,zz,yx,zx,zy,cube_neg,cube_one]
    rw [show (3:ℂ) = 1 + 1 + 1 by norm_num, add_smul,add_smul,one_smul]
    abel

lemma t_sq : (t:ℂ) * t * 3 = 1 := by
  have h : t*t*3 = 1 := by
    unfold t
    rw [← sq,div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  exact_mod_cast h

lemma square_proj (A : M) (h : A * A = (3:ℂ) • (1:M)) :
    proj A * proj A = proj A := by
  unfold proj
  rw [smul_mul_assoc,mul_smul_comm]
  simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,h,smul_smul]
  rw [smul_add (t:ℂ) A,smul_smul,← mul_assoc, t_sq, one_smul]
  module

lemma pos (A : M) (hs : Aᴴ = A) (h : A * A = (3:ℂ) • (1:M)) :
    ((1/4:ℂ) • proj A).PosSemidef := by
  have hstar : (proj A)ᴴ = proj A := by simp [proj,hs]
  have hp := posSemidef_conjTranspose_mul_self (proj A)
  rw [hstar,square_proj A h] at hp
  exact hp.smul (by norm_num [Complex.nonneg_iff,Complex.div_re,Complex.div_im,Complex.normSq_apply] : (0:ℂ) ≤ 1/4)

lemma pt_cube (k : Fin 3) (A : Q) (s : ℂ) (h : Aᵀ = s • A) :
    pt k (cube A) = s • cube A := by
  have swap (i j : Bit) : A j i = s * A i j := congrArg (fun D : Q => D i j) h
  ext i j
  fin_cases k <;> simp [pt,cube,kroneckerMap_apply]
  · rw [swap i.1 j.1]; ring
  · rw [swap i.2.1 j.2.1]; ring
  · rw [swap i.2.2 j.2.2]; ring

lemma pt_rho (k : Fin 3) : pt k rho = (1/4:ℂ) • proj W' := by
  have hx := pt_cube k X 1 (by ext i j; fin_cases i <;> fin_cases j <;> simp [X])
  have hy := pt_cube k Y (-1) (by ext i j; fin_cases i <;> fin_cases j <;> simp [Y])
  have hz := pt_cube k Z 1 (by ext i j; fin_cases i <;> fin_cases j <;> simp [Z])
  have plus (A B : M) : pt k (A+B) = pt k A + pt k B := by
    ext i j; simp only [pt,of_apply,Matrix.add_apply]; split_ifs <;> rfl
  have scale (r : ℂ) (A : M) : pt k (r • A) = r • pt k A := by
    ext i j; simp only [pt,of_apply,Matrix.smul_apply]; split_ifs <;> rfl
  have ident : pt k 1 = 1 := by
    ext ⟨i,j,l⟩ ⟨a,b,c⟩
    fin_cases k <;> simp [pt,one_apply, Prod.mk.injEq, eq_comm]
  simp only [rho,proj,W,W',scale,plus,ident,hx,hy,hz,one_smul,neg_one_smul,sub_eq_add_neg]

lemma trOne : (1:M).trace = 8 := by norm_num [trace_one,Idx,Bit,Fintype.card_prod]
lemma trProj : (proj W).trace = 4 := by
  simp only [proj,trace_smul,trace_add,trOne,props.2.2.1,smul_eq_mul]
  norm_num

lemma state : PPT rho ∧ rho.rank = 4 := by
  obtain ⟨hs,hs',-,hh,hh'⟩ := props
  refine ⟨⟨pos W hs hh,?_,?_⟩,?_⟩
  · norm_num [rho,trace_smul,trProj]
  · intro k
    rw [pt_rho]
    exact pos W' hs' hh'
  · have hi : IsIdempotentElem (proj W).toLin' := by
      change ((proj W).toLin').comp (proj W).toLin' = _
      rw [← toLin'_mul,square_proj _ hh]
    have h := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hi).trace
    rw [trace_toLin'_eq,trProj] at h
    rw [rho, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
    change Module.finrank ℂ (LinearMap.range (proj W).toLin') = 4
    exact_mod_cast h.symm

def bx (v : Vec) : ℝ := 2*((v 0).re*(v 1).re + (v 0).im*(v 1).im)
def byy (v : Vec) : ℝ := 2*((v 0).re*(v 1).im - (v 0).im*(v 1).re)
def bz (v : Vec) : ℝ := normSq (v 0) - normSq (v 1)
lemma bloch (v : Vec) (h : unitVec v) :
    bx v ^ 2 + byy v ^ 2 + bz v ^ 2 = 1 := by
  simp only [unitVec,Fin.sum_univ_two,Complex.sq_norm,normSq_apply] at h
  simp only [bx,byy,bz,normSq_apply]
  linear_combination ((v 0).re * (v 0).re + (v 0).im * (v 0).im +
    ((v 1).re * (v 1).re + (v 1).im * (v 1).im) + 1) * h

lemma local_exp (v : Vec) :
    (X * ket v).trace = (bx v : ℂ) ∧ (Y * ket v).trace = (byy v : ℂ) ∧
    (Z * ket v).trace = (bz v : ℂ) := by
  refine ⟨?_,?_,?_⟩ <;> apply Complex.ext <;>
    simp only [trace,diag_apply,Fin.sum_univ_two,Matrix.mul_apply] <;> simp [ket,vecMulVec,X,Y,Z,bx,byy,bz,normSq_apply] <;> ring

def score (A : M) : ℝ := (W * A).trace.re
lemma on_product (a b c : Vec) (ha : unitVec a) (hb : unitVec b) (hc : unitVec c) :
    score (product a b c) ≤ 1 := by
  have bound (x y z : ℝ) (hz : z^2 ≤ 1) : x*(y*z) ≤ (x^2 + y^2)/2 := by
    nlinarith [sq_nonneg (x-y*z),mul_le_mul_of_nonneg_left hz (sq_nonneg y)]
  have C := bloch c hc
  simp only [score,W,product,cube,add_mul,← mul_kronecker_mul,trace_add,trace_kronecker,
    (local_exp a).1,(local_exp a).2.1,(local_exp a).2.2,
    (local_exp b).1,(local_exp b).2.1,(local_exp b).2.2,
    (local_exp c).1,(local_exp c).2.1,(local_exp c).2.2,
    ← ofReal_mul,← ofReal_add,ofReal_re]
  linarith [bloch a ha, bloch b hb,
    bound (bx a) (bx b) (bx c) (by nlinarith [sq_nonneg (byy c),sq_nonneg (bz c)]),
    bound (byy a) (byy b) (byy c) (by nlinarith [sq_nonneg (bx c),sq_nonneg (bz c)]),
    bound (bz a) (bz b) (bz c) (by nlinarith [sq_nonneg (bx c),sq_nonneg (byy c)])]

lemma witness {A : M} (h : FullySeparable A) : score A ≤ 1 := by
  obtain ⟨n,p,a,b,c,hp,hs,hv,rfl⟩ := h
  simp only [score,Finset.mul_sum,mul_smul_comm,trace_sum,trace_smul,smul_eq_mul,
    Complex.re_sum,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  calc
    _ ≤ ∑ i, p i := Finset.sum_le_sum fun i _ => by
      simpa only [score,mul_one] using mul_le_mul_of_nonneg_left
        (on_product _ _ _ (hv i).1 (hv i).2.1 (hv i).2.2) (hp i)
    _ = _ := hs

lemma score_mix (l : ℝ) : score (mix rho l) = (1-l) * (3*t) := by
  have h : (W * mix rho l).trace = (((1-l) * (3*t) : ℝ) : ℂ) := by
    simp only [mix,rho,proj,mul_add,mul_smul_comm,mul_one,props.2.2.2.1,trace_add,
      trace_smul,trOne,props.2.2.1,smul_eq_mul]
    push_cast
    ring
  unfold score
  rw [h,ofReal_re]

theorem below_threshold (l : ℝ) (hl : l < 1 - 1 / Real.sqrt 3) :
    ¬ FullySeparable (mix rho l) := by
  intro h
  have score_le := witness h
  rw [score_mix] at score_le
  have tp : 0 < t := by unfold t; positivity
  have ht : t*t*3 = 1 := by exact_mod_cast t_sq
  change l < 1 - t at hl
  nlinarith [mul_lt_mul_of_pos_right hl tp]

theorem main : ¬ ∀ A : M, PPT A → A.rank = 4 →
    FullySeparable (mix A (1 - 1 / Real.sqrt 2)) := by
  intro h
  apply below_threshold _ _ (h rho state.1 state.2)
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))) 1

#print axioms main
end
end WhiteNoise
