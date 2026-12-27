import CombUnipotent.Analysis.SymplecticFixed

/-! # Complexifying a basis of the real form -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
namespace Fixed
open scoped ComplexConjugate
open Complex

def linear (f : Phase l →ₗ[ℝ] space C) : CPhase l →ₗ[ℂ] V where
  toFun z := sum C (f (realPart z),f (imaginary z))
  map_add' x y := by
    change (((f (realPart (x+y)) : space C) : V) + I • (f (imaginary (x+y)) : V)) =
      (_ + I • _) + (_ + I • _)
    simp
    abel
  map_smul' a x := by
    simp only [real_smul,imag_smul,map_smul,map_sub,map_add,sum,LinearMap.coe_mk,
      AddHom.coe_mk,Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower,
      RingHom.id_apply]
    conv_rhs => lhs; rw [← re_add_im a]
    simp only [← coe_smul]
    rw [smul_add ((a.re : ℂ) + a.im * I),smul_smul ((a.re : ℂ) + a.im * I),add_mul,
      mul_assoc,I_mul_I]
    module

@[simp] theorem linear_inc (f : Phase l →ₗ[ℝ] space C) (x) :
    linear f (inc x) = (f x : V) := by simp [linear,sum]

theorem linear_bijective (hC : C.ε * C.d = 1) (f : Phase l ≃ₗ[ℝ] space C) :
    Function.Bijective (linear f.toLinearMap) := by
  constructor
  · intro x y h
    have he : (f (realPart x),f (imaginary x)) = (f (realPart y),f (imaginary y)) :=
      injective (C := C) h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    rw [← split x,← split y,f.injective h₁,f.injective h₂]
  · intro x
    obtain ⟨⟨y,z⟩,h⟩ := onto hC x
    obtain ⟨p,rfl⟩ := f.surjective y
    obtain ⟨q,rfl⟩ := f.surjective z
    refine ⟨inc p + I • inc q,?_⟩
    rw [map_add,map_smul,linear_inc,linear_inc]
    exact h

def J (C : ClassicalSpace V) : Module.End ℝ (space C) where
  toFun x := ⟨-C.L x,by
    change C.J (-C.L x) = _
    rw [map_neg,C.comm,x.property]⟩
  map_add' x y := by
    apply Subtype.ext
    change -C.L ((x:V) + (y:V)) = -C.L x + -C.L y
    rw [map_add,neg_add_rev,add_comm]
  map_smul' r x := by
    apply Subtype.ext
    change -C.L (r • (x:V)) = r • (-C.L x)
    rw [← coe_smul,← coe_smul,map_smul,smul_neg]

theorem J_sq (hd : C.d = -1) (x : space C) : J C (J C x) = -x := by
  apply Subtype.ext
  change -C.L (-C.L x) = -(x : V)
  rw [map_neg,neg_neg,C.L_sq,hd,neg_one_smul]

end Fixed
end BMSZ.Analysis.Symplectic
