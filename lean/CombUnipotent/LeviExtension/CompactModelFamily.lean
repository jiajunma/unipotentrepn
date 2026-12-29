import CombUnipotent.LeviExtension.CompactModelWeights
import CombUnipotent.LeviExtension.CompactModelProjection
import CombUnipotent.LeviExtension.CompactModelTest
import CombUnipotent.LeviExtension.CompactModelProper

/-! # A compact type on the three integration variables -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open WavefrontRow.Incidence.Germs
open MeasureTheory
open scoped Classical

variable {G K S H E V : Type} [Group G] [Group K] [Group S] [Group H]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [T2Space E] [AddCommGroup V] [Module ℂ V]
    {π : G →* (E →L[ℂ] E)} {T : K →* Module.End ℂ V}
    {θ : S → ℂ} {ι : G →* H} {η : S →* H} {i : K →* H}

/-- The coefficient vector on the three variables of the compact
projection of a pure section. -/
def chartFamily (π : G →* (E →L[ℂ] E)) (θ : S → ℂ)
    (T : K →* Module.End ℂ V) (p : V →ₗ[ℂ] E) (x : K × G × S) :
    V →ₗ[ℂ] E :=
  θ x.2.2 • (π x.2.1).toLinearMap.comp (p.comp (T x.1⁻¹))

theorem chartFamily_fibre {p : V →ₗ[ℂ] E} (hp : p ∈ chartWeights i ι η θ π T)
    (x : K × G × S) (hx : chartArgument i ι η x = 1) :
    chartFamily π θ T p x = p := by
  apply LinearMap.ext
  intro v
  exact chart_overlap_test i ι η θ (action π).act T p hp x.1 x.2.1 x.2.2 hx v

variable [TopologicalSpace G] [TopologicalSpace K] [IsTopologicalGroup K]
    [TopologicalSpace S] [FiniteDimensional ℂ V]

omit [Group S] [T2Space E] in
theorem chartFamily_continuous (hπ : ∀ v, Continuous fun g ↦ π g v)
    (hθ : Continuous θ) (ht : continuousTest T) (p : V →ₗ[ℂ] E) (v : V) :
    Continuous fun x ↦ chartFamily π θ T p x v := by
  let b := Module.finBasis ℂ V
  have hv (x : K × G × S) : chartFamily π θ T p x v =
      θ x.2.2 • ∑ j, b.repr (T x.1⁻¹ v) j • π x.2.1 (p (b j)) := by
    change θ x.2.2 • π x.2.1 (p (T x.1⁻¹ v)) = _
    conv_lhs => rw [← b.sum_repr (T x.1⁻¹ v)]
    simp only [map_sum,map_smul]
  simp_rw [hv]
  apply (hθ.comp continuous_snd.snd).smul
  apply continuous_finsetSum
  intro j _
  exact ((ht v (b.coord j)).comp continuous_fst.inv).smul
    ((hπ (p (b j))).comp continuous_snd.fst)

end BMSZ.Theory.LeviExtension
