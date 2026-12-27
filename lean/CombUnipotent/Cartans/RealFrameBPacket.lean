import CombUnipotent.Cartans.RealFrameBTable
import CombUnipotent.Cartans.RealParameterBDelta
import CombUnipotent.Cartans.FamilyPacket

/-! # Packet comparison for the real type B character family -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit Cartans Symbols Continuation
variable {xs : DualPart} {p q : ℕ} {K : Type} [Group K]

/-- The unpaired real line is positive precisely when the positive
residual dimension is odd. -/
def positive (x : Cartan p q) : Bool := (p - (2*x.t + x.a)) % 2 == 1

theorem remaining (h : DualOrbit xs (root .B)) (hz : Form xs .B (p,q)) (x : Cartan p q) :
    (p - (2*x.t + x.a)) % 2 + (q - (2*x.t + x.a)) % 2 = 1 := by
  have hp := x.pos
  have hq := x.neg
  have ht := total_rank h hz
  omega

def choices (o : Orders xs p q) (x : Cartan p q) : RootsAt x :=
  Chamber.roots ((o x).symm.trans (Fintype.equivFin _)) (positive x)

theorem choices_covariant (o : Orders xs p q) (x : Cartan p q) :
    Covariant (choices o x) := Chamber.covariant _ _

variable {s : Analysis.Kind} {z : Signs}

/-- The real computation uses the original character families, their
normalizer classes and their stabilizer signs. -/
def realTable (h : DualOrbit xs (root s)) (D : K ≃* integralPair xs s)
    (hz : Form xs s z) (hs : s = .B) : OrbitTable K := by
  subst s
  obtain ⟨p,q⟩ := z
  let o := coordinateOrder h hz
  exact table o (choices o) (choices_covariant o) h D

theorem real_geometry (h : DualOrbit xs (root s)) (i : Branch) (D : K ≃* integralPair xs s)
    (hz : Form xs s z) (hs : s = .B) :
    Nonempty ((realTable h D hz hs).Geometry (finiteTable h i D hz)) := by
  subst s
  obtain ⟨p,q⟩ := z
  let o := coordinateOrder h hz
  exact geometry o (choices o) (choices_covariant o) h D

end BMSZ.Counting.CartanB.Langlands

namespace BMSZ.Theory.Packet
open Counting.CartanB.Langlands

variable (P : Packet) (h : P.s = .B)

def withOddTori (h : P.s = .B) : Packet :=
  {P with table := realTable P.orbit P.coordinates.ambient P.form h}

theorem odd_frames : (P.withOddTori h).CartanFrames :=
  real_geometry P.orbit P.i P.coordinates.ambient P.form h

theorem odd_representatives : (P.withOddTori h).CartanRepresentatives :=
  (P.withOddTori h).representatives_of_frames (P.odd_frames h)

theorem frames_of_odd_tori (e : P.table.Geometry (P.withOddTori h).table) : P.CartanFrames := by
  obtain ⟨D⟩ := P.odd_frames h
  exact ⟨e.trans D⟩

end BMSZ.Theory.Packet
