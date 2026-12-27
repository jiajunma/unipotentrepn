import CombUnipotent.Cartans.RealFrameDTable
import CombUnipotent.Cartans.RealMatrixEvenComplex
import CombUnipotent.Cartans.FamilyPacket

/-! # Packet comparison for the real type D character families -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Orbit Cartans Symbols Continuation
open scoped Classical

variable {xs : DualPart} {K : Type} [Group K]
variable {s : Analysis.Kind} {z : Signs}

/-- The real computation uses the original character families, their
normalizer classes and their stabilizer signs. -/
def realTable (h : DualOrbit xs (root s)) (D : K ≃* integralPair xs s)
    (hz : Form xs s z) (hs : s = .D) : OrbitTable K := by
  subst s
  obtain ⟨p,q⟩ := z
  exact table D (ordersD h hz)

theorem real_geometry (h : DualOrbit xs (root s)) (i : Branch) (D : K ≃* integralPair xs s)
    (hz : Form xs s z) (hs : s = .D) :
    Nonempty ((realTable h D hz hs).Geometry (finiteTable h i D hz)) := by
  subst s
  obtain ⟨p,q⟩ := z
  exact geometry D (ordersD h hz)

end BMSZ.Counting.CartanD.Langlands

namespace BMSZ.Theory.Packet
open Counting.CartanD.Langlands

variable (P : Packet) (h : P.s = .D)

def withEvenTori (h : P.s = .D) : Packet :=
  {P with table := realTable P.orbit P.coordinates.ambient P.form h}

theorem even_frames : (P.withEvenTori h).CartanFrames :=
  real_geometry P.orbit P.i P.coordinates.ambient P.form h

theorem even_representatives : (P.withEvenTori h).CartanRepresentatives :=
  (P.withEvenTori h).representatives_of_frames (P.even_frames h)

theorem frames_of_even_tori (e : P.table.Geometry (P.withEvenTori h).table) : P.CartanFrames := by
  obtain ⟨D⟩ := P.even_frames h
  exact ⟨e.trans D⟩

end BMSZ.Theory.Packet
