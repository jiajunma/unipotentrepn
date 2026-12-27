import CombUnipotent.Analysis.CartanLieReality

/-! # Reading the noncompact Lie algebra on the two grading summands -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

open Module Regular LinearMap.BilinForm

variable (C) [FiniteDimensional ℂ V]

abbrev posDim := finrank ℂ (Plus C)
abbrev negDim := finrank ℂ (Minus C)

def pos (i : Fin (posDim C)) := (finBasis ℂ (Plus C) i).val
def neg (j : Fin (negDim C)) := (finBasis ℂ (Minus C) j).val

theorem S_pos (i) : C.S (pos C i) = pos C i := plus C (finBasis ℂ (Plus C) i).property
theorem S_neg (i) : C.S (neg C i) = -neg C i := minus C (finBasis ℂ (Minus C) i).property

theorem read_zero (f : V →ₗ[ℂ] ℂ) (hp : ∀ i, f (pos C i) = 0)
    (hn : ∀ i, f (neg C i) = 0) (x : V) : f x = 0 := by
  have hp' : f.domRestrict (Plus C) = 0 := (finBasis ℂ (Plus C)).ext hp
  have hn' : f.domRestrict (Minus C) = 0 := (finBasis ℂ (Minus C)).ext hn
  have h₁ : x + C.S x ∈ Plus C := by
    rw [End.mem_eigenspace_iff,map_add,C.S_sq,one_smul,add_comm]
  have h₂ : x - C.S x ∈ Minus C := by
    rw [End.mem_eigenspace_iff,map_sub,C.S_sq,neg_smul,one_smul,neg_sub]
  have h₃ : f (x + C.S x) = 0 := DFunLike.congr_fun hp' ⟨_,h₁⟩
  have h₄ : f (x - C.S x) = 0 := DFunLike.congr_fun hn' ⟨_,h₂⟩
  rw [map_add] at h₃
  rw [map_sub] at h₄
  rw [← sub_eq_zero.mp h₄,← two_mul] at h₃
  exact (mul_eq_zero.mp h₃).resolve_left two_ne_zero

variable {C}

def coeff (C : ClassicalSpace V) (x y : V) : C.p →ₗ[ℂ] ℂ :=
  (C.B.flip y).comp ((LinearMap.applyₗ x).comp C.p.subtype)

omit [FiniteDimensional ℂ V] in
theorem coeff_symm (A : C.p) (x y : V) :
    coeff C y x A = -C.ε * coeff C x y A := by
  change C.B (A.val y) x = -C.ε * C.B (A.val x) y
  rw [C.B_swap x,eq_neg_of_add_eq_zero_right (A.property.1 x y),neg_mul,mul_neg]

omit [FiniteDimensional ℂ V] in
theorem coeff_grade (A : C.p) (x y : V) :
    coeff C (C.S x) (C.S y) A = -C.d * coeff C x y A := by
  change C.B (A.val (C.S x)) (C.S y) = -C.d * C.B (A.val x) y
  have he := A.property.2 x
  have he' : A.val (C.S x) = -C.S (A.val x) := by rw [he,neg_neg]
  rw [he']
  rw [neg_left,C.B_S,neg_mul]

omit [FiniteDimensional ℂ V] in
theorem coeff_swap_zero (A : C.p) {x y} (h : coeff C x y A = 0) :
    coeff C y x A = 0 := by rw [coeff_symm,h,mul_zero]

theorem coeff_inj (A : C.p)
    (h₁ : ∀ i j, coeff C (pos C i) (pos C j) A = 0)
    (h₂ : ∀ i j, coeff C (pos C i) (neg C j) A = 0)
    (h₃ : ∀ i j, coeff C (neg C i) (neg C j) A = 0) : A = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply C.nondegenerate.1
  intro y
  refine read_zero C ((C.B.flip y).comp A.val) ?_ ?_ x
  · intro i
    exact read_zero C (C.B (A.val (pos C i))) (h₁ i) (h₂ i) y
  · intro i
    exact read_zero C (C.B (A.val (neg C i))) (fun j ↦ coeff_swap_zero A (h₂ j i)) (h₃ i) y

theorem same_dim (hd : C.d = 1) : finrank ℂ C.p ≤ posDim C * negDim C := by
  let f : C.p →ₗ[ℂ] (Fin (posDim C) × Fin (negDim C) → ℂ) :=
    LinearMap.pi fun i ↦ coeff C (pos C i.1) (neg C i.2)
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro A h
    refine coeff_inj A ?_ (fun i j ↦ congrFun h (i,j)) ?_
    · intro i j
      have he := coeff_grade A (pos C i) (pos C j)
      rw [S_pos,S_pos,hd,neg_mul,one_mul] at he
      exact neg_eq_self.mp he.symm
    · intro i j
      have he := coeff_grade A (neg C i) (neg C j)
      rw [S_neg,S_neg,hd,neg_mul,one_mul] at he
      have hn (x y : V) : coeff C (-x) (-y) A = coeff C x y A := by
        change C.B (A.val (-x)) (-y) = C.B (A.val x) y
        rw [map_neg A.val,neg_left,map_neg,neg_neg]
      rw [hn] at he
      exact neg_eq_self.mp he.symm
  simpa only [finrank_pi,Fintype.card_prod,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hi

end BMSZ.Analysis.Polar.Lie
