import CombUnipotent.Cartans.RealParameterRootStabilizer
import CombUnipotent.Cartans.RealParameterCoroot

/-! # The affine action on a fixed root subcoset -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Symbols Cartans CartanSp Roots
variable {xs : DualPart} {s : Analysis.Kind} {G : Type} [Group G]
  {T : OrbitTable G} {D : G ≃* integralPair xs s} (E : Coordinates T D)

abbrev Adjoint (xs : DualPart) (s : Analysis.Kind) := rootSpan s (Indices xs s)

variable (a : Indices xs s → ℤ)
include E

theorem linear_mem (g : G) (x : Adjoint xs s) :
    (integral D).linear g x.val ∈ rootSpan s _ := by
  have h := translates E g x.val
  have h₀ := translates E g 0
  rw [sub_zero] at h₀
  have hh := ((rootSpan s _).sub_mem_iff_left x.property).mp h
  rwa [← zero_add x.val, Coset.translate, (rootSpan s _).add_mem_iff_right h₀] at hh

def rootLinear (g : G) : Adjoint xs s →+ Adjoint xs s where
  toFun x := ⟨_,linear_mem E g x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

def rootAct (g : G) (x : Adjoint xs s) : Adjoint xs s :=
  ⟨(integral D).act g (a+x.val) - a, by
    rw [← integral_act E, (full_stabilizer E _ _).mpr ⟨g,rfl⟩, add_sub_cancel_left]
    exact x.property⟩

theorem rootAct_eq (g : G) (x : Adjoint xs s) :
    a + (rootAct E a g x).val = (integral D).act g (a+x.val) :=
  add_sub_cancel _ _

def rootAction : Coset G (Adjoint xs s) where
  act := rootAct E a
  linear := rootLinear E
  one x := by
    apply Subtype.ext
    apply add_left_cancel (a := a)
    rw [rootAct_eq, Coset.one]
  mul g h x := by
    apply Subtype.ext
    apply add_left_cancel (a := a)
    rw [rootAct_eq, rootAct_eq, rootAct_eq, Coset.mul]
  translate g x y := by
    apply Subtype.ext
    change (integral D).act g (a + (x.val + y.val)) - a =
      (integral D).act g (a + x.val) - a + (integral D).linear g y.val
    rw [← add_assoc, Coset.translate, sub_add_eq_add_sub]

theorem root_equivariant (g : G) (x : Adjoint xs s) :
    (coset E).act (T.incl g) (a + rootInclusion s _ x) =
      a + rootInclusion s _ ((rootAction E a).act g x) := by
  rw [integral_act]
  exact (rootAct_eq E a g x).symm

end BMSZ.Counting.RealTorus.Coherent.Signed
