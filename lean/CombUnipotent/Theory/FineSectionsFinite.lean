import CombUnipotent.Theory.FineExteriorSections
import CombUnipotent.Analysis.OpenCellCompactOneParamAll
import CombUnipotent.Analysis.OpenCellCompactAmbientAction

/-! # Right finite scalar functions are smooth in the compact section model -/

noncomputable section

namespace BMSZ.Theory.FineSections
open Analysis.OpenCell.Compact
open FineExterior (RightFinite)
open scoped Classical

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- Right translations on continuous functions. -/
def right (k : K) : Module.End ℂ C(K,ℂ) where
  toFun f := ⟨fun x ↦ f (x*k),f.continuous.comp (continuous_id.mul continuous_const)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Use the compact-open norm topology on the span of the orbit. -/
def orbit (f : C(K,ℂ)) : Submodule ℂ C(K,ℂ) :=
  Submodule.span ℂ (Set.range fun k ↦ right k f)

theorem orbit_mem (f : C(K,ℂ)) : f ∈ orbit f := by
  apply Submodule.subset_span
  exact ⟨1,by ext k; change f (k*1) = f k; rw [mul_one]⟩

theorem orbit_stable {f g : C(K,ℂ)} (k : K) (hg : g ∈ orbit f) : right k g ∈ orbit f := by
  induction hg using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j,rfl⟩ := hu
    apply Submodule.subset_span
    refine ⟨k*j,?_⟩
    ext x
    exact congrArg f (mul_assoc x k j).symm
  | zero => exact (map_zero (right k)).symm ▸ (orbit f).zero_mem
  | add u v _ _ hu hv => rw [map_add]; exact (orbit f).add_mem hu hv
  | smul c u _ hu => rw [map_smul]; exact (orbit f).smul_mem c hu

theorem orbit_finite {f : C(K,ℂ)} (hf : RightFinite f) :
    FiniteDimensional ℂ (orbit f) := by
  obtain ⟨A,hA,ha⟩ := hf
  let L : C(K,ℂ) →ₗ[ℂ] (K → ℂ) := FunLike.coeLinearMap ℂ C(K,ℂ)
  have he : orbit f ≤ A.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ha k
  let l : orbit f →ₗ[ℂ] A := (L.comp (orbit f).subtype).codRestrict A (fun v ↦ he v.prop)
  refine FiniteDimensional.of_injective l ?_
  intro x y h
  exact Subtype.ext (ContinuousMap.ext (congrFun (congrArg Subtype.val h)))

variable [CompactSpace K]

/-- Real-linear action on the finite-dimensional orbit span. -/
def rotation (f : C(K,ℂ)) (hf : RightFinite f) : K →* (orbit f →L[ℝ] orbit f) :=
  letI := orbit_finite hf
  { toFun := fun k ↦ (LinearMap.toContinuousLinearMap
      ((right k).restrict (fun _ hv ↦ orbit_stable k hv : ∀ v ∈ orbit f, right k v ∈ orbit f))).restrictScalars ℝ
    map_one' := by
      apply ContinuousLinearMap.ext
      intro v
      apply Subtype.ext
      ext x
      exact congrArg v.val (mul_one x)
    map_mul' := by
      intro k j
      apply ContinuousLinearMap.ext
      intro v
      apply Subtype.ext
      ext x
      exact congrArg v.val (mul_assoc x k j).symm }

theorem rotation_continuous (f : C(K,ℂ)) (hf : RightFinite f) :
    Continuous (rotation f hf) := by
  have := orbit_finite hf
  have := Module.Finite.trans ℂ (orbit f) (R := ℝ)
  apply continuous_clm_apply.mpr
  intro v
  have h : Continuous (fun k ↦ right k v.val) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (v.val.continuous.comp
      (continuous_snd.mul continuous_fst))
  exact h.subtype_mk _

end BMSZ.Theory.FineSections
