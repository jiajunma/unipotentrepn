import CombUnipotent.Cartans.RealMatrixMarkedInput

/-! # The packet theorem for the marked SO family on a prescribed classical space -/

noncomputable section

namespace BMSZ.Theory.Packet
open Counting.Cartans Counting.RealMatrix.TypeDModel
open scoped Classical
variable (P : Packet) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} (hs : P.s = .D) (d : Input C P.z.1 P.z.2 P.xs)

theorem oriented_input (hs : P.s = .D) (he : C.ε = 1) (hd : C.d = 1)
    (hz : C.gradingSignature = P.z) : Nonempty (Input C P.z.1 P.z.2 P.xs) := by
  have h := P.orbit
  have hf := P.form
  rw [hs] at h hf
  exact input_exists h hf he hd hz

def orientedCartans (hs : P.s = .D) (d : Input C P.z.1 P.z.2 P.xs) : Packet :=
  { P with table := givenTable P.orbit P.coordinates.ambient P.form hs d }

theorem oriented_frames : (P.orientedCartans hs d).CartanFrames :=
  given_geometry P.orbit P.coordinates.ambient P.form hs d P.i

theorem oriented_representatives : (P.orientedCartans hs d).CartanRepresentatives :=
  (P.orientedCartans hs d).representatives_of_frames (P.oriented_frames hs d)

theorem frames_of_oriented_cartans (h : P.table.Geometry (P.orientedCartans hs d).table) :
    P.CartanFrames := by
  obtain ⟨e⟩ := P.oriented_frames hs d
  exact ⟨h.trans e⟩

theorem representatives_of_oriented_cartans
    (h : P.table.Geometry (P.orientedCartans hs d).table) : P.CartanRepresentatives :=
  P.representatives_of_frames (P.frames_of_oriented_cartans hs d h)

end BMSZ.Theory.Packet
