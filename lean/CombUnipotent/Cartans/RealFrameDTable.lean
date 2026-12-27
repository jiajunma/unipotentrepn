import CombUnipotent.Cartans.RealFrameDMatch

/-! # All type D parameter classes under the determinant-one cross action -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Cartans Orbit Symbols Continuation

variable {xs : DualPart} {p q : ℕ} {K : Type} [Group K]
  (D : K ≃* integralPair xs .D) (e : OrdersD xs p q)

/-- The representative comes from the actual orbit under the subgroup,
with its own stabilizer and the lift read from its character family. -/
def table : OrbitTable K where
  ambient := crossD xs
  incl := (orbitTable D e).incl
  inj := (orbitTable D e).inj
  C := All e
  index := by
    letI := (orbitTable D e).index
    exact Fintype.ofEquiv _ (enumerate D e)
  stab z := Physical z.2.out.out
  sign z := imaginary z.2.out.out
  quadratic _ := imaginary_sq _

def compare : FullChange (table D e) (orbitTable D e) where
  cross := MulEquiv.refl _
  integral _ := rfl
  index := (enumerate D e).symm
  compare y := Classical.choice (by
    obtain ⟨z,rfl⟩ := (enumerate D e).surjective y
    erw [(enumerate D e).symm_apply_apply z]
    obtain ⟨u,h⟩ := chosen D e z
    exact ⟨comparison D e z u h⟩)

theorem geometry : Nonempty ((table D e).Geometry (orbitTable D e)) :=
  ⟨(compare D e).geometry⟩

end BMSZ.Counting.CartanD.Langlands
