import CombUnipotent.Cartans.RealMatrixBMarkedMatch

/-! # The odd Cartan table built from SO-conjugacy on the given classical space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Regular CartanB CartanB.Langlands
open Cartans Orbit Symbols Continuation
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q : ℕ} {xs : DualPart} {K : Type} [Group K]

structure Input (C : ClassicalSpace V) (p q : ℕ) : Prop where
  he : C.ε = 1
  hd : C.d = 1
  hs : C.gradingSignature = (p,q)
  hp : _root_.Odd (p+q)

variable (h : DualOrbit xs (root .B)) (D : K ≃* integralPair xs .B)
  (o : Orders xs p q) (d : Input C p q)

def Input.presentation (x : Cartan p q) :
    Σ H, Place C H x.t (compact p q x).s (compact p q x).r (Fin x.a) (positive x) :=
  Classical.choice (by
    obtain ⟨H,_,h⟩ := Regular.TypeB.exists_in d.he d.hd d.hs d.hp x
    obtain ⟨a⟩ := position_iff.mp h
    exact ⟨H,a⟩)

def chamber (x : Cartan p q) := (o x).symm.trans (Fintype.equivFin _)
abbrev Representatives (C : ClassicalSpace V) :=
  Σ x : Cartan p q, RealOrbits C (positive x) (o x) (chamber o x)

def enumerate : Representatives o C ≃ AllOrbits o :=
  Equiv.sigmaCongrRight fun x ↦ toFrames (d.presentation x).2

def subgroupTable : OrbitTable K where
  ambient := IntegralWeyl (Bpart xs .B).I (Gpart xs .B).I
  incl := (CartanB.orbitTable h D o).incl
  inj := (CartanB.orbitTable h D o).inj
  C := Representatives o C
  index := by
    letI := allFinite h o
    exact Fintype.ofEquiv _ (enumerate o d).symm
  stab z := Stab z.2.out.out.param
  sign z := (imaginaryChar _ _ _ _).comp
    (conjugator (Chamber.covariant (chamber o z.1) (positive z.1)) z.2.out.out.param)
  quadratic _ _ := imaginary_sq _

def tableChange : FullChange (subgroupTable h D o d) (CartanB.orbitTable h D o) where
  cross := MulEquiv.refl _
  integral _ := rfl
  index := enumerate o d
  compare z := Classical.choice (matchRows (d.presentation z.1).2 z.2)

theorem geometric : Nonempty ((subgroupTable h D o d).Geometry (CartanB.orbitTable h D o)) :=
  ⟨(tableChange h D o d).geometry⟩

end BMSZ.Counting.RealMatrix.TypeBModel
