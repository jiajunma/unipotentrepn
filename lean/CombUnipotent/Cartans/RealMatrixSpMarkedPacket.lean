import CombUnipotent.Cartans.RealMatrixSpMarkedInput

/-! # The symplectic packet from real subgroups, labelled weight lines and full characters -/

noncomputable section

namespace BMSZ.Theory.Packet
open Counting.Cartans Counting.RealMatrix.TypeSpModel
open scoped Classical
variable (P : Packet) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} (hs : P.s = .C ∨ P.s = .M) (d : Input C (rank P.xs P.s))

omit [FiniteDimensional ℂ V] in
theorem symplectic_input (hs : P.s = .C ∨ P.s = .M) (he : C.ε = -1) (hd : C.d = -1)
    (hz : C.gradingSignature = P.z) : Input C (rank P.xs P.s) :=
  input P.orbit P.form hs he hd hz

def symplecticCartans (_hs : P.s = .C ∨ P.s = .M) (d : Input C (rank P.xs P.s)) : Packet :=
  { P with table := givenTable P.coordinates.ambient d }

theorem symplectic_subgroup_frames : (P.symplecticCartans hs d).CartanFrames :=
  given_geometry P.orbit P.coordinates.ambient P.form hs d P.i

theorem symplectic_subgroup_representatives : (P.symplecticCartans hs d).CartanRepresentatives :=
  (P.symplecticCartans hs d).representatives_of_frames (P.symplectic_subgroup_frames hs d)

theorem frames_of_symplectic_cartans (h : P.table.Geometry (P.symplecticCartans hs d).table) :
    P.CartanFrames := by
  obtain ⟨e⟩ := P.symplectic_subgroup_frames hs d
  exact ⟨h.trans e⟩

theorem representatives_of_symplectic_cartans
    (h : P.table.Geometry (P.symplecticCartans hs d).table) : P.CartanRepresentatives :=
  P.representatives_of_frames (P.frames_of_symplectic_cartans hs d h)

end BMSZ.Theory.Packet
