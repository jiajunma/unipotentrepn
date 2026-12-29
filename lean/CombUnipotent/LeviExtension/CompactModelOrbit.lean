import CombUnipotent.LeviExtension.CompactModelFunctions

/-! # Right translates of a compact vector coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open scoped Classical

variable {K E : Type} [Group K] [AddCommGroup E] [Module ℂ E]
    {f : K → E}

/-- Right translation before imposing any overlap condition. -/
def vectorRight (k : K) : Module.End ℂ (K → E) where
  toFun f x := f (x*k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def vectorOrbit (f : K → E) : Submodule ℂ (K → E) :=
  Submodule.span ℂ (Set.range fun k ↦ vectorRight k f)

theorem vectorOrbit_mem (f : K → E) : f ∈ vectorOrbit f := by
  apply Submodule.subset_span
  refine ⟨1,funext fun k ↦ ?_⟩
  exact congrArg f (mul_one k)

theorem vectorOrbit_stable (k : K) {u : K → E} (hu : u ∈ vectorOrbit f) :
    vectorRight k u ∈ vectorOrbit f := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨j,rfl⟩ := h
    apply Submodule.subset_span
    exact ⟨k*j,funext fun x ↦ congrArg f (mul_assoc x k j).symm⟩
  | zero => rw [map_zero]; exact (vectorOrbit f).zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact (vectorOrbit f).add_mem ha hb
  | smul c _ _ ha => rw [map_smul]; exact (vectorOrbit f).smul_mem c ha

def vectorAction (f : K → E) : K →* Module.End ℂ (vectorOrbit f) where
  toFun k := ((vectorRight k).comp (vectorOrbit f).subtype).codRestrict _
    (fun v ↦ vectorOrbit_stable k v.prop)
  map_one' := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (funext fun k ↦ congrArg v.val (mul_one k))
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (funext fun k ↦ congrArg v.val (mul_assoc k a b).symm)

theorem vectorAction_apply (k : K) (v : vectorOrbit f) (l : K) :
    (vectorAction f k v).val l = v.val (l*k) := rfl

variable [TopologicalSpace K] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E]

theorem vectorOrbit_finite (hf : f ∈ compactCoefficients K E) :
    FiniteDimensional ℂ (vectorOrbit f) := by
  obtain ⟨_,U,hU,h⟩ := hf
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact h k

theorem vectorOrbit_continuous [IsTopologicalGroup K] (hf : Continuous f)
    {u : K → E} (h : u ∈ vectorOrbit f) : Continuous u := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨k,rfl⟩ := h
    exact hf.comp (continuous_id.mul continuous_const)
  | zero => exact continuous_const
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c _ _ ha => exact continuous_const.smul ha

end BMSZ.Theory.LeviExtension
