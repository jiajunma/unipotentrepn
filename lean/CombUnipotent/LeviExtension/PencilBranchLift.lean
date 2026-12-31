import CombUnipotent.LeviExtension.PencilDoubleFormula
import CombUnipotent.LeviExtension.PencilOrbitPair
import CombUnipotent.LeviExtension.PencilOrbitEmbedding
import CombUnipotent.LeviExtension.PencilOrbitProjection
import CombUnipotent.LeviExtension.PencilOrbitDiagonal
import CombUnipotent.LeviExtension.PencilOrbitConjugate
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram

/-! # Lifting the conjugator through the cover gives the required witness -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T L Z : End ℂ V} {E : Submodule ℂ V}
    (hE : Isotropic Q E) {G : Type} [Group G] (s : Cover G Q)
    {x y : End ℂ (middle Q E)} {z : ℂ}
    {Y : SYD}

/-- Lifting the conjugator through the cover gives the required witness. -/
theorem pencil_branch_lift (g : G) (hi : ∃ i ∈ Q.complexK, i.conj (z • grading hE + middleLift hE x) = z • grading hE + middleLift hE y) : ∃ k : G, total hE s g z y = total hE s k z x := by
  obtain ⟨i, hKi, he⟩ := hi
  obtain ⟨k₀, hk⟩ := s.onto i hKi
  refine ⟨g * k₀, ?_⟩
  simp only [total]
  rw [← he, ← hk, map_mul]
  apply LinearMap.ext
  intro v
  rfl

end BMSZ.Theory.LeviExtension.Effective
