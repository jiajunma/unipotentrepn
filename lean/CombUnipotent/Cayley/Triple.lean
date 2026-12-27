import CombUnipotent.Cayley.Nilpotence
import CombUnipotent.Moment.Uniqueness

/-! # The three generators and the two equivariance diagrams of (9.5) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A real normal triple, allowing the zero homomorphism. The three
relations with L encode negative transpose. -/
structure Normal (C : ClassicalSpace V) where
  H : Module.End ℂ V
  E : Module.End ℂ V
  F : Module.End ℂ V
  ef : E*F - F*E = H
  he : H*E - E*H = (2:ℂ) • E
  hf : H*F - F*H = -(2:ℂ) • F
  h : RealElement C H
  e : RealElement C E
  f : RealElement C F
  lh (x : V) : C.L (H x) = -H (C.L x)
  le (x : V) : C.L (E x) = -F (C.L x)
  lf (x : V) : C.L (F x) = -E (C.L x)

namespace Normal

variable {C : ClassicalSpace V} (t : Normal C)

def X := odd t.H t.E t.F

theorem sh (x : V) : C.S (t.H x) = -t.H (C.S x) := by
  simp only [S,LinearMap.smul_apply,t.lh,smul_neg,map_smul]

theorem se (x : V) : C.S (t.E x) = -t.F (C.S x) := by
  simp only [S,LinearMap.smul_apply,t.le,smul_neg,map_smul]

theorem sf (x : V) : C.S (t.F x) = -t.E (C.S x) := by
  simp only [S,LinearMap.smul_apply,t.lf,smul_neg,map_smul]

theorem minus : t.X ∈ C.p := by
  refine ⟨C.g.add_mem (C.g.add_mem t.h.skew (C.g.smul_mem I t.e.skew))
    (C.g.smul_mem I t.f.skew),fun x ↦ ?_⟩
  simp only [X,odd,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,t.sh,t.se,t.sf,
    smul_neg]
  abel

theorem adjoint (x y : V) : C.h (t.E x) y = C.h x (t.F y) := by
  rw [ClassicalSpace.h,ClassicalSpace.h,t.le,t.f.real,LinearMap.BilinForm.neg_left,
    eq_neg_of_add_eq_zero_left (t.f.skew _ _),neg_neg]

variable [FiniteDimensional ℂ V]

theorem raising : IsNilpotent t.E := weight_nilpotent t.he (by norm_num)
theorem lowering : IsNilpotent t.F := weight_nilpotent t.hf (by norm_num)

theorem similar : (change t.F t.lowering).conj (imaginary t.E) = t.X :=
  change_conj t.ef t.hf t.lowering

theorem nilpotent : IsNilpotent t.X := by
  rw [← t.similar]
  exact (t.raising.smul I).map ((change t.F t.lowering).conjAlgEquiv ℂ)

end Normal

end BMSZ.Cayley
