import CombUnipotent.Analysis.CartanRegularRows

/-!
# Orthogonal isotropic directions in the defining space

The grading involution is self-adjoint for the positive form.
If J exchanges the two graded summands, choose the needed vectors
in the positive summand alone.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Regular

open RootDensity ClassicalSpace Module Conjugacy
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (C : ClassicalSpace V)

abbrev Plus := C.S.eigenspace 1
abbrev Minus := C.S.eigenspace (-1)

theorem plus {x : V} (hx : x ∈ Plus C) : C.S x = x := by
  rw [End.mem_eigenspace_iff] at hx
  simpa using hx

theorem minus {x : V} (hx : x ∈ Minus C) : C.S x = -x := by
  rw [End.mem_eigenspace_iff] at hx
  simpa using hx

theorem h_zero {x y : V} (hx : x ∈ Plus C) (hy : y ∈ Minus C) : C.h x y = 0 := by
  have h := grade_sym C x y
  rw [plus C hx,minus C hy] at h
  simp only [ClassicalSpace.h,map_neg] at h
  exact neg_eq_self.mp h.symm

theorem plus_J (h : C.d = 1) {x : V} (hx : x ∈ Plus C) : C.J x ∈ Plus C := by
  have he := C.J_S x
  rw [plus C hx,h,one_smul] at he
  rw [End.mem_eigenspace_iff,one_smul]
  exact he.symm

theorem minus_J (h : C.d = 1) {x : V} (hx : x ∈ Minus C) : C.J x ∈ Minus C := by
  have he := C.J_S x
  rw [minus C hx,h,one_smul,map_neg] at he
  rw [End.mem_eigenspace_iff,neg_one_smul]
  exact he.symm

theorem swap_J (h : C.d = -1) {x : V} (hx : x ∈ Plus C) : C.J x ∈ Minus C := by
  have he := C.J_S x
  rw [plus C hx,h,neg_one_smul] at he
  rw [End.mem_eigenspace_iff,neg_one_smul]
  exact neg_eq_iff_eq_neg.mp he.symm

structure Directions (n : ℕ) where
  x : Fin n → V
  orth : ∀ i j, C.h (x i) (x j) = if i = j then 2 else 0
  null : ∀ i j, C.h (x i) (C.L (x j)) = 0
  real : C.ε * C.d = 1 → ∀ i, C.J (x i) = x i
  skew : C.ε * C.d = -1 → ∀ i j, C.h (x i) (C.J (x j)) = 0 ∧
    C.h (x i) (C.L (C.J (x j))) = 0

theorem hadd (x y z : V) : C.h (x+y) z = C.h x z + C.h y z := by simp [ClassicalSpace.h]

theorem hadd' (x y z : V) : C.h z (x+y) = C.h z x + C.h z y := by simp [ClassicalSpace.h]

def combine {n : ℕ} (p q : Fin n → V) (hp : ∀ i, p i ∈ Plus C)
    (hq : ∀ i, q i ∈ Minus C)
    (hu : ∀ i j, C.h (p i) (p j) = if i = j then 1 else 0)
    (hv : ∀ i j, C.h (q i) (q j) = if i = j then 1 else 0)
    (hr : C.ε * C.d = 1 → ∀ i, C.J (p i + q i) = p i + q i)
    (hs : C.ε * C.d = -1 → ∀ i j,
      C.h (p i) (C.J (p j)) = 0 ∧ C.h (q i) (C.J (p j)) = 0 ∧
      C.h (p i) (C.J (q j)) = 0 ∧ C.h (q i) (C.J (q j)) = 0) : Directions C n where
  x i := p i + q i
  orth i j := by
    rw [hadd,hadd',hadd',hu,hv,h_zero C (hp i) (hq j),flip_zero C (h_zero C (hp j) (hq i))]
    split <;> norm_num
  null i j := by
    rw [C.L_eq_phase_S,map_add,plus C (hp j),minus C (hq j),hsmul',hadd,hadd',hadd',
      hu,flip_zero C (h_zero C (hp j) (hq i))]
    have h₁ := h_zero C (hp i) (hq j)
    have h₂ := hv i j
    simp only [ClassicalSpace.h,map_neg] at h₁ h₂ ⊢
    rw [h₁,h₂]
    ring
  real := hr
  skew h i j := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs h i j
    constructor
    · rw [map_add,hadd,hadd',hadd',h₁,h₂,h₃,h₄]; simp
    · rw [← C.comm,C.L_eq_phase_S,map_add,plus C (hp j),minus C (hq j),map_smulₛₗ,
        map_add,map_neg,hsmul',hadd,hadd',hadd',h₁,h₂]
      have h₃' : C.h (p i) (-C.J (q j)) = 0 := by
        simpa [ClassicalSpace.h] using h₃
      have h₄' : C.h (q i) (-C.J (q j)) = 0 := by
        simpa [ClassicalSpace.h] using h₄
      rw [h₃',h₄']; simp

variable [FiniteDimensional ℂ V]

theorem choose_plus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : Fintype.card ι ≤ finrank ℂ (Plus C)) :
    ∃ v : ι → V, (∀ i, v i ∈ Plus C) ∧
      ∀ i j, C.h (v i) (v j) = if i = j then 1 else 0 := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin (finrank ℂ (Plus C))) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let b := stdOrthonormalBasis ℂ (Plus C)
  refine ⟨fun i ↦ (b (e i)).val,fun i ↦ (b (e i)).property,fun i j ↦ ?_⟩
  have he := b.inner_eq_ite (e j) (e i)
  simp only [e.injective.eq_iff,eq_comm (a := j)] at he
  exact he

end BMSZ.Analysis.Polar.Regular
