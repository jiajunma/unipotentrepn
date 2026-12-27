import CombUnipotent.Cartans.RealFrameQInput

/-! # Quaternionic packet representatives from the real returning matrices -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting.Cartans Counting.CartanQ.Langlands
variable (P : Packet) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} (d : Input C P.s P.z)

def quaternionicCartans : Packet :=
  { P with table := givenTable P.orbit P.i P.coordinates.ambient P.form d }

theorem quaternionic_table :
    (P.quaternionicCartans d).table = P.withCartans.table :=
  given_eq P.orbit P.i P.coordinates.ambient P.form d

theorem quaternionic_subgroup_frames : (P.quaternionicCartans d).CartanFrames := by
  change Nonempty ((P.quaternionicCartans d).table.Geometry P.withCartans.table)
  rw [P.quaternionic_table d]
  exact P.computed_frames

theorem quaternionic_subgroup_representatives :
    (P.quaternionicCartans d).CartanRepresentatives :=
  (P.quaternionicCartans d).representatives_of_frames (P.quaternionic_subgroup_frames d)

theorem frames_of_quaternionic_cartans
    (h : P.table.Geometry (P.quaternionicCartans d).table) : P.CartanFrames :=
  ⟨(P.quaternionic_table d) ▸ h⟩

theorem representatives_of_quaternionic_cartans
    (h : P.table.Geometry (P.quaternionicCartans d).table) : P.CartanRepresentatives :=
  P.representatives_of_frames (P.frames_of_quaternionic_cartans d h)

end BMSZ.Theory.Packet
