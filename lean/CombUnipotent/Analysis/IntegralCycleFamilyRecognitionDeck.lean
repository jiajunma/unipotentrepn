import CombUnipotent.Analysis.IntegralCycleFamilyDualRow
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionActual

/-! # The genuine sign on the small parabolic of the doubled group -/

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

/-- The normalized modulus contributes no sign on an involution. -/
theorem scalar_involution {S : Type} [Group S] [TopologicalSpace S]
    [IsTopologicalGroup S] [LocallyCompactSpace S] (χ : S → ℂ)
    (z : S) (hz : z*z = 1) : targetScalar χ z = χ z := by
  have hm : (Measure.modularCharacter z : ℝ) ^ 2 = 1 := by
    rw [sq,← NNReal.coe_mul,← map_mul,hz,map_one,NNReal.coe_one]
  have h : (Measure.modularCharacter z : ℝ) = 1 :=
    (sq_eq_one_iff.mp hm).resolve_right
      (ne_of_gt (lt_of_lt_of_le neg_one_lt_zero (Measure.modularCharacter z).2))
  simp only [targetScalar,h,Real.sqrt_one,Complex.ofReal_one,one_mul]

/-- The second embedding on the doubled group maps a nontrivial deck
element to a nontrivial deck element. -/
theorem deck_right (F : Family A U R s xs q) (k : Cases s xs)
    (hu : U.sig.kind = .M) (g : U.G) (hg : U.native.defining.data.rep g = 1) (hn : g ≠ 1) :
    s = .B ∧ R.native.defining.data.rep (F.ι g) = 1 ∧ F.ι g ≠ 1 := by
  let d := F.d k
  have ha : A.sig.kind = .M := d.src.trans (d.tgt.symm.trans hu)
  refine ⟨?_,?_,?_⟩
  · rw [← F.kind k]
    exact (dual_dual (F.S k).sig.kind).symm.trans (congrArg Kind.dual (d.tgt.symm.trans hu))
  · apply Subtype.ext
    apply LinearEquiv.ext
    intro z
    apply d.space.e.injective
    have h := d.diagonal 1 g z
    rw [F.right,map_one,one_mul,map_one,hg] at h
    exact h
  · rw [← F.right k]
    exact fun h ↦ hn ((d.genuine ha).2 (h.trans (map_one _).symm))

variable (u : F.Coordinates k)

/-- The small component contains the whole defining kernel, including
when the initial group has dimension zero. -/
theorem deck_small (g : U.G) (hg : U.native.defining.data.rep g = 1) :
    g ∈ u.frame.native.W.small :=
  u.frame.native.W.levi_small (u.frame.native.W.kernel_levi g ((u.C₂.kernel g).mpr hg))

theorem deck_sign (ψ : u.frame.native.large →* ℂ)
    (hψ : s = .B → ∀ t : u.frame.native.large,
      R.native.defining.data.rep t.val = 1 → t ≠ 1 → ψ t = -1)
    (hu : U.sig.kind = .M) (g : U.G) (hg : U.native.defining.data.rep g = 1) (hn : g ≠ 1) :
    targetScalar (ψ.comp (smallLift u.frame.native.diagonal))
      (⟨g,deck_small u g hg⟩ : u.frame.native.W.small) = -1 := by
  obtain ⟨hs,he,hne⟩ := deck_right F k hu g hg hn
  rw [scalar_involution]
  · exact hψ hs (smallLift u.frame.native.diagonal ⟨g,deck_small u g hg⟩) he
      (fun h ↦ hne (congrArg Subtype.val h))
  · apply Subtype.ext
    have h := RadicalCover.square_eq (u.C₂.small (F.phase k).target)
      (((u.C₂.kernel g).mpr hg).trans (map_one _).symm)
    exact h.trans (one_mul _)

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
