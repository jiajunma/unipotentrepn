import CombUnipotent.AC.PacketMember
import CombUnipotent.AC.PacketClassSound
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.PacketRepresentative

/-!
# The characters at the zero-dimensional seed

The labels live in the space of functions on the whole compact cover.
Equal functions give a single label even when the cover has only one sheet.
-/

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The character on the constant term after removing the vacuum twist. -/
def inverseVacuum (s : Cover G Q) (g : G) : ℂ := s.vacuum g⁻¹

/-- The two possible characters, identifying duplicates. -/
abbrev Label (s : Cover G Q) := {φ : G → ℂ // φ = 1 ∨ φ = inverseVacuum s}

/-- The scalar compact operators indexed by a character. -/
def scalar (a : Label s) (g : G) : Module.End ℂ ℂ :=
  a.val g • (1 : Module.End ℂ ℂ)

end BMSZ.AC.PacketDescent.Seed
