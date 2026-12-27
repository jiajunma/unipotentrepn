import CombUnipotent.Analysis.SymplecticUnitary
import CombUnipotent.Analysis.SchwartzComplete
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Strong continuity on the compact group gives continuous frame changes
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
open Heisenberg

variable {K : Type*} [TopologicalSpace K]
open Filter Topology

variable [CompactSpace K]

theorem joint (f : K → Model l →L[ℂ] Model l)
    (h : ∀ x, Continuous (fun k ↦ f k x)) :
    Continuous (fun p : Model l × K ↦ f p.2 p.1) := by
  have hb : BaireSpace (Model l) := by
    let : IsCountablyGenerated (uniformity (Model l)) :=
      IsUniformAddGroup.uniformity_countably_generated
    let := UniformSpace.pseudoMetricSpace (Model l)
    infer_instance
  let : PolynormableSpace ℂ (Model l) :=
    (schwartz_withSeminorms ℂ (Coord l) ℂ).toPolynormableSpace
  have he : Equicontinuous (fun k x ↦ f k x) :=
    (PolynormableSpace.banach_steinhaus (𝓕 := f)
      (fun x ↦ (isCompact_range (h x)).isVonNBounded ℂ)).equicontinuous
  apply continuous_iff_continuousAt.mpr
  intro p
  have hd : Tendsto (fun t : Model l × K ↦ f t.2 p.1) (𝓝 p) (𝓝 (f p.2 p.1)) :=
    ((h p.1).comp continuous_snd).continuousAt
  refine hd.congr_uniformity ?_
  rw [tendsto_def]
  intro U hU
  filter_upwards [continuous_fst.continuousAt.eventually (he p.1 U hU)] with q hq
  exact hq q.2

end BMSZ.Analysis.Symplectic
