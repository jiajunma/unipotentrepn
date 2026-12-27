import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionTransfer

/-! # Wavefront data at a concrete preceding stage -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment
open MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
open Moment.Cycle.Stabilizer.FamilyBounds

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

open Moment.Cycle.Stabilizer.FamilyBounds.Weak
variable {S : Stage} {i : Cases s xs} (Z : Diagrams S.toClassicalGroup U R s xs q i)
  (u : Z.family.Coordinates k) {X : Smooth S}

local instance : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
local instance : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [AddCommGroup W] [Module ℂ W] [UniformSpace W]
  [IsUniformAddGroup W] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  [FirstCountableTopology W] {M : Induction.Model U.G U.G V W 1 X.π}

set_option maxHeartbeats 1200000 in
/-- The wavefront input used in the chart of Theorem 7.5, with both
genuineness assertions and both compact averaging assertions proved. -/
def transfer_of_row
    (r : Result X)
    (ψ : u.frame.native.large →* ℂ)
    (hψ : s = .B → ∀ t : u.frame.native.large,
      R.native.defining.data.rep t.val = 1 → t ≠ 1 → ψ t = -1)
    (hr : ∀ h y, M.b h y = y*h)
    (he : ∀ (w : fixed M.δ) (z : u.frame.native.W.small) y,
      targetScalar (ψ.comp (smallLift u.frame.native.diagonal)) z •
        M.fib.ev (z.val⁻¹ * y) w.val = M.fib.ev y w.val)
    (c : covariance (Z.phase k).source X.π)
    (c' : covariance (Z.phase i).target M.target)
    (h : ∀ y, Continuous fun b ↦ M.target b y)
    (w : RealCycles Z u X.π M.target) : RealTransfer u X.π M.target := by
  haveI : CompleteSpace X.E := r.complete
  haveI : IsUniformAddGroup (fixed M.δ) := .comap (fixed M.δ).toAddSubgroup.subtype
  haveI : CompleteSpace (fixed M.δ) := (fixed_closed (δ := M.δ)).completeSpace_coe
  haveI : FirstCountableTopology (fixed M.δ) := IsInducing.subtypeVal.firstCountableTopology
  exact RealCycles.transfer Z u r.genuine (genuine_target u ψ hψ hr he) c c' X.strong h w

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
