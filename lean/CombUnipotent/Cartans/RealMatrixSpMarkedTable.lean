import CombUnipotent.Cartans.RealMatrixSpMarkedShapes

/-! # Inducing lines of real Cartans before restriction to the integral Weyl group -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeSpModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Regular Standard CartanSp CartanSp.Langlands
open Cartans Orbit Symbols Continuation
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {n : ℕ} {H H' : Subgroup (V ≃ₗ[ℂ] V)}

variable {xs : DualPart} {K : Type} [Group K] {s : Analysis.Kind}
  (m : Bool) (D : K ≃* integralPair xs s)

abbrev rank (xs : DualPart) (s : Analysis.Kind) := rankB xs s + rankG xs s
abbrev Shapes (xs : DualPart) (s : Analysis.Kind) := Forms (AxisB xs s) (AxisG xs s)
abbrev Orders (xs : DualPart) (s : Analysis.Kind) :=
  ∀ x : Shapes xs s, AxisB xs s ⊕ AxisG xs s ≃ x.coords

variable (o : Orders xs s) (d : Input C (rank xs s))

def chamber (x : Shapes xs s) := (o x).symm.trans (Fintype.equivFin _)

abbrev Representatives (C : ClassicalSpace V) :=
  Σ x : Shapes xs s, RealOrbits C m (o x) (chamber o x)

def enumerate : Representatives m o C ≃ All m o :=
  Equiv.sigmaCongrRight fun x ↦ toFrames (d.presentation x).2

def subgroupTable : OrbitTable K where
  ambient := CartanSp.Cross (AxisB xs s) (AxisG xs s)
  incl := (CartanSp.orbitTable m D o).incl
  inj := (CartanSp.orbitTable m D o).inj
  C := Representatives m o C
  index := by
    letI := allFinite m o
    exact Fintype.ofEquiv _ (enumerate m o d).symm
  stab z := Stab z.2.out.out.param
  sign z := (imSign _ _ _).comp
    (conjugator (fromSpace_covariant (chamber o z.1)) z.2.out.out.param)
  quadratic _ _ := imSign_sq _

def tableChange : FullChange (subgroupTable m D o d) (CartanSp.orbitTable m D o) where
  cross := MulEquiv.refl _
  integral _ := rfl
  index := enumerate m o d
  compare z := Classical.choice (matchRows (d.presentation z.1).2 z.2)

theorem geometric :
    Nonempty ((subgroupTable m D o d).Geometry (CartanSp.orbitTable m D o)) :=
  ⟨(tableChange m D o d).geometry⟩

end BMSZ.Counting.RealMatrix.TypeSpModel
