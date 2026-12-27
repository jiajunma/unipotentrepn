import CombUnipotent.Cartans.RealParameterSignedTable

/-! # The affine Weyl action on the matrix Cartans of a packet -/

noncomputable section

namespace BMSZ.Counting.RealTorus.Coherent.Signed
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Symbols Cartans CartanSp
variable {xs : DualPart} {s : Analysis.Kind} {G : Type} [Group G]
  {T U : OrbitTable G} {D : G ≃* integralPair xs s} (E : Coordinates U D)

def transport (F : T.Geometry U) : Coordinates T D where
  read := E.read.comp F.cross.toMonoidHom
  inj := E.inj.comp F.cross.injective
  range w := by
    rw [← E.range w]
    exact ⟨fun ⟨v,hv⟩ ↦ ⟨F.cross v,hv⟩, fun ⟨u,hu⟩ ↦
      ⟨F.cross.symm u, by simp [hu]⟩⟩
  integral g := by simp [F.integral, E.integral]

def coordinates (P : BMSZ.Theory.Packet) :
    Coordinates P.matrixTable P.coordinates.ambient :=
  transport (finite_coordinates P.orbit P.i P.coordinates.ambient P.form)
    (Classical.choice P.matrix_frames)

def coset (E : Coordinates T D) : Coset T.ambient (Indices xs s → ℤ) :=
  (action (goodHalf s) _ _).comp E.read

def integral (D : G ≃* integralPair xs s) : Coset G (Indices xs s → ℤ) :=
  (action (goodHalf s) _ _).comp ((CartanSp.restrict xs s).comp D.toMonoidHom)

theorem acts (w : U.ambient) (ν : Indices xs s → ℤ) :
    weight (goodHalf s) ((coset E).act w ν) =
      linear (E.read w) (weight (goodHalf s) ν) :=
  weight_act _ _ _

theorem integral_act (g : G) (ν : Indices xs s → ℤ) :
    (coset E).act (U.incl g) ν = (integral D).act g ν := by
  change act _ (E.read (U.incl g)) ν = _
  rw [E.integral]
  rfl

theorem integral_linear (g : G) (ν : Indices xs s → ℤ) :
    (coset E).linear (U.incl g) ν = (integral D).linear g ν := by
  change linear (E.read (U.incl g)) ν = _
  rw [E.integral]
  rfl

abbrev Lattice (P : BMSZ.Theory.Packet) := Indices P.xs P.s → ℤ

def matrix (P : BMSZ.Theory.Packet) : Coset P.matrixTable.ambient (Lattice P) :=
  coset (coordinates P)

theorem matrix_integral (P : BMSZ.Theory.Packet) (g : P.G) (ν : Lattice P) :
    (matrix P).act (P.matrixTable.incl g) ν = (integral P.coordinates.ambient).act g ν :=
  integral_act (coordinates P) g ν

end BMSZ.Counting.RealTorus.Coherent.Signed
