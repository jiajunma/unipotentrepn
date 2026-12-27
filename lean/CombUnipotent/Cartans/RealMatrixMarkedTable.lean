import CombUnipotent.Cartans.RealMatrixMarkedMatch
import CombUnipotent.Cartans.RealFrameDPacket

/-! # Orbits of oriented parameters on a prescribed space in the counting table -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Regular CartanD CartanD.Langlands
open Cartans Orbit Symbols Continuation
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q : ℕ} {xs : DualPart} {K : Type} [Group K]

open CartanSp (AxisB AxisG)

abbrev axesD (xs : DualPart) := Fintype.card (AxisB xs .D ⊕ AxisG xs .D)

/-- A single preferred volume on the given space serves all shapes. -/
structure Input (C : ClassicalSpace V) (p q : ℕ) (xs : DualPart) where
  he : C.ε = 1
  hd : C.d = 1
  hs : C.gradingSignature = (p,q)
  vol : Volume C (axesD xs)

variable (D : K ≃* integralPair xs .D) (e : OrdersD xs p q) (d : Input C p q xs)

def Input.presentation (x : Shape p q) :
    Σ H, Place C H x.pairs x.s x.r (Fin x.split) := Classical.choice (by
  obtain ⟨H,_,h⟩ := Regular.TypeD.exists_in d.he d.hd d.hs x
  obtain ⟨a⟩ := position_iff.mp h
  exact ⟨H,a⟩)

abbrev Representatives := Σ x : Shape p q, RealOrbits d.vol (e x) (chamber (e x))

def enumerate : Representatives e d ≃ CartanD.Langlands.All e :=
  Equiv.sigmaCongrRight fun x ↦ orbitEquiv d.he d.hd (d.presentation x).2

def orientedTable : OrbitTable K where
  ambient := crossD xs
  incl := (CartanD.Langlands.table D e).incl
  inj := (CartanD.Langlands.table D e).inj
  C := Representatives e d
  index := by
    letI : Fintype (CartanD.Langlands.All e) := (CartanD.Langlands.table D e).index
    exact Fintype.ofEquiv _ (enumerate e d).symm
  stab z := Physical z.2.out.out.param
  sign z := imaginary z.2.out.out.param
  quadratic _ := imaginary_sq _

def tableChange : FullChange (orientedTable D e d) (CartanD.Langlands.table D e) where
  cross := MulEquiv.refl _
  integral _ := rfl
  index := enumerate e d
  compare z := matchRows d.he d.hd (d.presentation z.1).2 z.2

theorem geometric :
    Nonempty ((orientedTable D e d).Geometry (CartanD.orbitTable D e)) :=
  ⟨(tableChange D e d).geometry.trans (CartanD.Langlands.compare D e).geometry⟩

end BMSZ.Counting.RealMatrix.TypeDModel
