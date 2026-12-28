import CombUnipotent.Theory.WavefrontGermImage

/-! # The inducing representation on the embedded Levi -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
    (π : A.G →* (E →L[ℂ] E)) (ψ : u.frame.native.large →* ℂ)
    (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ)

include hπ hψ in
theorem act_one (l : LeviCover u) (hl : embed u l = 1) :
    (leviAction u π ψ).act l = 1 :=
  LinearMap.ext (kernel u π ψ hπ hψ l hl)

def inducing (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : u.frame.native.Natural ψ) : Action (Levi u) where
  V := E
  tadd := (leviAction u π ψ).tadd
  tsmul := (leviAction u π ψ).tsmul
  hausdorff := (leviAction u π ψ).hausdorff
  act := descendHom u (leviAction u π ψ).act (act_one u π ψ hπ hψ)
  cont l := (leviAction u π ψ).cont (lift u l)

theorem inducing_apply (l : LeviCover u) (x : E) :
    (inducing u π ψ hπ hψ).act ((embed u).rangeRestrict l) x =
      linearCharacter u ψ l.2 • π l.1 x := by
  have h := descend_apply u (leviAction u π ψ).act (act_one u π ψ hπ hψ) l
  exact DFunLike.congr_fun h x

theorem middle_action (g : A.G) (x : E) :
    (inducing u π ψ hπ hψ).act ((embed u).rangeRestrict (g,1)) x = π g x := by
  rw [inducing_apply]
  simp
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
