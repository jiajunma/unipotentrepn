import CombUnipotent.Cartans.RealMatrixBMarkedInput

/-! # The type B packet from real subgroups, labelled weight lines and full characters -/

noncomputable section

namespace BMSZ.Theory.Packet
open Counting.Cartans Counting.RealMatrix.TypeBModel
open scoped Classical
variable (P : Packet) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} (hs : P.s = .B) (d : Input C P.z.1 P.z.2)

omit [FiniteDimensional ℂ V] in
theorem odd_input (hs : P.s = .B) (he : C.ε = 1) (hd : C.d = 1)
    (hz : C.gradingSignature = P.z) : Input C P.z.1 P.z.2 := by
  have h := P.orbit
  have hf := P.form
  rw [hs] at h hf
  exact input h hf he hd hz

def oddCartans (hs : P.s = .B) (d : Input C P.z.1 P.z.2) : Packet :=
  { P with table := givenTable P.orbit P.coordinates.ambient P.form hs d }

theorem odd_subgroup_frames : (P.oddCartans hs d).CartanFrames :=
  given_geometry P.orbit P.coordinates.ambient P.form hs d P.i

theorem odd_subgroup_representatives : (P.oddCartans hs d).CartanRepresentatives :=
  (P.oddCartans hs d).representatives_of_frames (P.odd_subgroup_frames hs d)

theorem frames_of_odd_cartans (h : P.table.Geometry (P.oddCartans hs d).table) :
    P.CartanFrames := by
  obtain ⟨e⟩ := P.odd_subgroup_frames hs d
  exact ⟨h.trans e⟩

theorem representatives_of_odd_cartans
    (h : P.table.Geometry (P.oddCartans hs d).table) : P.CartanRepresentatives :=
  P.representatives_of_frames (P.frames_of_odd_cartans hs d h)

end BMSZ.Theory.Packet
