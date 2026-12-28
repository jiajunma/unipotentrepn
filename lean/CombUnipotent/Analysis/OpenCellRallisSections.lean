import CombUnipotent.Analysis.OpenCellCompactTenStatement
import CombUnipotent.Analysis.IntegralTenResidue
import CombUnipotent.Analysis.QuotientDualGraph

/-! # Normalized scalar sections for the decompositions of Lemma 7.9 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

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
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

/-- The smooth compact realization and the normalized scalar for a single
degenerate principal series. No representation on the preceding row occurs. -/
structure ScalarSection (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ)
    (L : Sections R) where
  compact : L.X →L[ℂ] C(R.native.K,ℂ)
  inj : Function.Injective compact
  full : FullScalar compact (u.frame.native.large.comap R.native.K.subtype)
    (Extension.restriction R.native.K.subtype (u.frame.native.char ψ))
    (Extension.smooth {d | Direction d})
  formula : ∀ (x : L.X) (t : u.frame.native.large) (b : R.native.K),
    compact (L.τ (t.val * R.native.K.subtype b) x) 1 =
      u.frame.native.char ψ t * compact x b

namespace ScalarSection
variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L L' : Sections R}

theorem translate (S : ScalarSection u ψ L) (x : L.X) (b : R.native.K) :
    S.compact (L.τ (R.native.K.subtype b) x) 1 = S.compact x b := by
  simpa using S.formula x 1 b

theorem range (S : ScalarSection u ψ L) (T : ScalarSection u ψ L') :
    Set.range S.compact = Set.range T.compact :=
  Set.ext fun f ↦ (S.full f).trans (T.full f).symm

end ScalarSection

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
