import CombUnipotent.AC.SeedLineMember
import CombUnipotent.AC.ClassicalVacuum

/-! # Full compact sectors at the zero-dimensional seed -/

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The union of the actual quotients for the zero ideal, indexed by the full sector. -/
abbrev Sectors (s : Cover G Q) :=
  Σ χ : G → ℂ, PacketClass ⊥ χ s

/-- The line with trivial compact action. -/
def ordinary (s : Cover G Q) : Label s := ⟨1, Or.inl rfl⟩

/-- The label with inverse vacuum action. -/
def twisted (s : Cover G Q) : Label s := ⟨inverseVacuum s, Or.inr rfl⟩

/-- The two choices of action, prior to testing whether they agree. -/
def sheetLabel (s : Cover G Q) : Bool → Label s
  | false => ordinary s
  | true => twisted s

variable [Subsingleton V]

/-- Class of the line in its specified sector. -/
def classOf (a : Label s) : Sectors s :=
  ⟨a.val, toClass ⊥ a.val (line a) (line_member a)⟩

end BMSZ.AC.PacketDescent.Seed
