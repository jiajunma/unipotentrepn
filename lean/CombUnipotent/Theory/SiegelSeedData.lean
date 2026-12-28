import CombUnipotent.Analysis.OpenCellRallisSequence

/-! # The Siegel plane and the determinant block for a scalar induction -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

structure Frame (C : ClassicalSpace V) where
  X : Submodule ℂ V
  stable : ∀ x ∈ X, C.J x ∈ X
  null : ∀ x ∈ X, ∀ y ∈ X, C.B x y = 0
  split : IsCompl X (X.map C.L)

def Keeps (X : Submodule ℂ V) (g : C.realGroup) := ∀ x ∈ X, g.val x ∈ X

abbrev rep (R : ClassicalGroup) : R.G →* R.space.realGroup := R.native.defining.data.rep

namespace Frame
variable (D : Frame C)

def block {g : C.realGroup} (hg : Keeps D.X g) : End ℂ D.X :=
  g.val.toLinearMap.restrict (fun x hx ↦ hg x hx)

end Frame
end BMSZ.Theory.SiegelSeed
