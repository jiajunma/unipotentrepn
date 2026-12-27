import CombUnipotent.Theory.FineStageScalar
import CombUnipotent.Theory.SectionCompactModel

/-! # Smooth recovery of a finite-dimensional family of vectors -/

noncomputable section

namespace BMSZ.Theory.FineStage
open Analysis.OpenCell.Compact
open FineExterior (Picture RightFinite)
open scoped Classical

open FineSections (rotation orbit orbit_mem orbit_finite rotation_continuous)
variable {K : Type} [Group K]

/-- Apply a linear functional after all right translations. -/
def coefficient (l : (K → ℂ) →ₗ[ℂ] ℂ) : Module.End ℂ (K → ℂ) where
  toFun f k := l (fun x ↦ f (x*k))
  map_add' _ _ := by funext k; exact map_add l _ _
  map_smul' _ _ := by funext k; exact map_smul l _ _

theorem coefficient_finite (l : (K → ℂ) →ₗ[ℂ] ℂ) {f : K → ℂ} (hf : RightFinite f) :
    RightFinite (coefficient l f) := by
  obtain ⟨V,hV,hv⟩ := hf
  refine ⟨V.map (coefficient l),Module.Finite.map _ _,fun k ↦ ⟨_,hv k,?_⟩⟩
  funext x
  change l (fun g ↦ f (g*x*k)) = l (fun g ↦ f (g*(x*k)))
  simp only [mul_assoc]

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- Continuity only uses the restriction of the functional to the
finite-dimensional orbit span. -/
theorem coefficient_continuous (l : (K → ℂ) →ₗ[ℂ] ℂ) {f : C(K,ℂ)}
    (hf : RightFinite f) : Continuous (coefficient l f) := by
  have := orbit_finite hf
  let L := l.comp ((FunLike.coeLinearMap ℂ C(K,ℂ)).comp (orbit f).subtype)
  let v : orbit f := ⟨f,orbit_mem f⟩
  exact L.continuous_of_finiteDimensional.comp
    ((rotation_continuous f hf).clm_apply (continuous_const (y := v)))

/-- Any linear reconstruction from right translates of a continuous
right finite scalar function is weakly smooth in the compact picture. -/
theorem smooth {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (L : (K → ℂ) →ₗ[ℂ] V) {f : K → ℂ} (hc : Continuous f) (hf : RightFinite f)
    {E : Set (ℝ → K)} (he : ∀ d ∈ E, Direction d) :
    SmoothInduction.Smooth E (fun k ↦ L (fun x ↦ f (x*k))) := by
  intro l n
  let F := coefficient (l.toLinearMap.comp L)
  have h : Continuous (F f) := coefficient_continuous _ (f := ⟨f,hc⟩) hf
  exact FineSections.smooth (f := ⟨F f,h⟩) (coefficient_finite (l.toLinearMap.comp L) hf) he n

end BMSZ.Theory.FineStage
