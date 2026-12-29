import CombUnipotent.LeviExtension.BaseAlgebra
import CombUnipotent.LeviExtension.BaseFinite

/-! # Exact recovery of compact finite functions from coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open MeasureTheory Module Analysis Analysis.OpenCell

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [NeZero μ]

include μ in
theorem recover {I : Type} (q : I → C(K,ℂ))
    (hs : ∀ i, star (q i) ∈ polynomials q)
    (hl : ∀ i k, left K k (q i) ∈ polynomials q)
    (hq : ∀ i, FiniteDimensional ℂ (Howe.orbit (left K) (q i)))
    (f : C(K,ℂ)) (hf : FiniteDimensional ℂ (Howe.orbit (left K) f))
    (h : ∀ x y, (∀ i, q i x = q i y) → f x = f y) : f ∈ polynomials q :=
  finite_in_closure μ (polynomials q).toSubmodule (invariant q hl) (locally_finite q hq)
    f hf (approximate q (star_closed q hs) f h)

end BMSZ.Theory.LeviExtension.CompactBase
