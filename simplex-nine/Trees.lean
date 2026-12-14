import Energy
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
