import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionDeck

/-! # The genuine sign on induced sections -/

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

variable {E V W : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {ρ : A.G →* (E →L[ℂ] E)} {M : Induction.Model U.G U.G V W 1 ρ}
  (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ)
  (hψ : s = .B → ∀ t : u.frame.native.large,
    R.native.defining.data.rep t.val = 1 → t ≠ 1 → ψ t = -1)
  (hr : ∀ h y, M.b h y = y*h)
  (he : ∀ (w : fixed M.δ) (z : u.frame.native.W.small) y,
    targetScalar (ψ.comp (smallLift u.frame.native.diagonal)) z •
      M.fib.ev (z.val⁻¹ * y) w.val = M.fib.ev y w.val)

include hψ hr he in
/-- The target is genuine by its actual transformation law on the
small parabolic. No infinitesimal character computation enters. -/
theorem genuine_target : InductionStep.Genuine U.native.defining M.target := by
  intro hu g hg hn w
  have h := (u.C₂.kernel g).mpr hg
  have hk := u.C₂.small (F.phase k).target
  have hi : g⁻¹ = g :=
    inv_eq_of_mul_eq_one_right ((RadicalCover.square_eq hk (h.trans (map_one _).symm)).trans
      (one_mul _))
  apply Subtype.ext
  apply M.fib.separate
  intro y
  change M.fib.ev y (M.R g w.val) = M.fib.ev y (-w.val)
  have hv := he w ⟨g,deck_small u g hg⟩ y
  rw [deck_sign u ψ hψ hu g hg hn,neg_one_smul,Subtype.coe_mk,
    hi,(RadicalCover.central hk h y).eq] at hv
  rw [M.rightW,hr,map_neg,← hv,neg_neg]

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
