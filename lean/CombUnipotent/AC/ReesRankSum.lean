import CombUnipotent.Analysis.StarGenerationRanks
import CombUnipotent.AC.ReesRankReads
import CombUnipotent.Analysis.IntegralCycleFamilyRanks
import CombUnipotent.Analysis.IntegralGradedProduct
import CombUnipotent.Analysis.IntegralPolarNoetherian

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open BMSZ.Analysis BMSZ.Analysis.SectionTen BMSZ.AC
open StarExact.IntegralTests InductionStep Moment Moment.OrbitFibre.Polarized
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {A : ClassicalGroup} {xs : DualPart} (d : A.CoverData)
  {J : Type} [Fintype J] {X : J → Type}
  [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
  [∀ j, TopologicalSpace (X j)] [∀ j, IsTopologicalAddGroup (X j)]

/-- The ranks on a finite sum are additive without a condition on the central character. -/
theorem ranked_direct_sum {t : ∀ j, A.G → X j →L[ℂ] X j} {w : J → SYD.Cycle}
    (h : ∀ j, ranked d xs (t j) (w j)) :
    ranked d xs (piAct t) (∑ j, w j) := by
  classical
  choose F hF hR using h
  let _ : ∀ j, IsNoetherian (Poly A.V) (F j).Gr :=
    fun j ↦ Moment.OrbitFibre.Polarized.graded_noetherian (hF j)
  refine ⟨Layers.product F, Layers.Good.sum hF, ?_⟩
  have transfer (M : J → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module (Poly A.V) (M j)]
      [∀ j, Module ℂ (M j)] [∀ j, IsScalarTower ℂ (Poly A.V) (M j)]
      [∀ j, IsNoetherian (Poly A.V) (M j)]
      (e : (Layers.product F).Gr ≃ₗ[Poly A.V] (∀ j, M j))
      (hM : ∀ j, (Moment.Cycle.orbitRanks A.space xs).reads (M j) (w j)) :
      (Moment.Cycle.orbitRanks A.space xs).reads (Layers.product F).Gr (∑ j, w j) :=
    OrbitRanks.reads_transport e.symm
      (Rees.reads_product M (Moment.Cycle.orbitRanks A.space xs) w hM)
  exact transfer (fun j ↦ (F j).Gr) (Layers.splitEquiv F) hR

end BMSZ.Theory.LeviExtension
