import CombUnipotent.Howe.JointBlockTest
import CombUnipotent.Howe.JointChangeModel

/-!
# Rank one tensors in the two Howe presentations

The input of a rank one map is contracted against the second
argument of the form. This fixes the signs in the trace and makes
the infinitesimal action on the two tensor factors covariant.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {P : ClassicalSpace V} {Q : ClassicalSpace W}
  {H : ClassicalSpace E}

def simple (P : ClassicalSpace V) (W : Type) [AddCommGroup W] [Module ℂ W] :
    V →ₗ[ℂ] W →ₗ[ℂ] (V →ₗ[ℂ] W) where
  toFun x :=
    { toFun y := (P.B.flip x).smulRight y
      map_add' y z := by ext; simp [smul_add]
      map_smul' c y := by ext; simp [smul_comm c] }
  map_add' x y := by ext; simp [add_smul]
  map_smul' c x := by ext; simp [smul_smul]

theorem simple_apply (x z : V) (y : W) :
    simple P W x y z = P.B z x • y := rfl

theorem simple_pre {X : End ℂ V} (hx : X ∈ P.g) (x : V) (y : W) :
    Fock.lie X 0 (simple P W x y) = simple P W (X x) y := by
  ext z
  rw [lie_apply,LinearMap.zero_comp,zero_sub,LinearMap.neg_apply,LinearMap.comp_apply,
    simple_apply,simple_apply,eq_neg_of_add_eq_zero_left (hx z x),neg_smul,neg_neg]

theorem simple_post (Y : End ℂ W) (x : V) (y : W) :
    Fock.lie 0 Y (simple P W x y) = simple P W x (Y y) := by
  ext z
  rw [lie_apply,LinearMap.comp_zero,sub_zero,LinearMap.comp_apply,simple_apply,map_smul]
  rfl

variable [FiniteDimensional ℂ V]

theorem adjoint_simple (x : V) (y : W) :
    P.bilAdjoint Q (simple P W x y) = (Q.B y).smulRight x := by
  symm
  apply P.bilAdjoint_unique
  intro a b
  rw [simple_apply,map_smul,LinearMap.smul_apply,LinearMap.smulRight_apply,map_smul,
    smul_eq_mul,smul_eq_mul,mul_comm]

theorem pairing_simple (x u : V) (y v : W) :
    P.homB Q (simple P W x y) (simple P W u v) = P.d * P.B x u * Q.B y v := by
  rw [homB_apply,adjoint_simple]
  have he : ((Q.B y).smulRight x).comp (simple P W u v) =
      (P.B.flip u).smulRight (Q.B y v • x) := by
    ext a
    rw [LinearMap.comp_apply,simple_apply,map_smul]
    rfl
  rw [he,LinearMap.trace_smulRight,map_smul,smul_eq_mul]
  change P.d * (Q.B y v * P.B x u) = _
  ring

end BMSZ.Howe.JointTest
