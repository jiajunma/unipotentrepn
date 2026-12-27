import CombUnipotent.Analysis.OpenCellCompactComparison

/-! # Reproducing a restricted compact type on the stabilizer -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {K L : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [MeasurableSpace L] [OpensMeasurableSpace L] [CompactSpace L]
  {dl : Measure L} [IsFiniteMeasure dl] [dl.IsOpenPosMeasure]
  {S : Submodule ℂ (K → ℂ)} [FiniteDimensional ℂ S]
  (hr : ∀ a f, f ∈ S → (fun k ↦ f (k*a)) ∈ S)
  {j : L →* K}

omit [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [Group L] [IsTopologicalGroup L]
  [MeasurableSpace L] [OpensMeasurableSpace L] [CompactSpace L] in
theorem weak_of_coordinates (f : L → S) (h : ∀ a, Continuous fun k ↦ (f k).val a)
    (P : Module.Dual ℂ S) : Continuous fun k ↦ P (f k) := by
  let R : Submodule ℂ (Module.Dual ℂ S) := {
    carrier := {P | Continuous fun k ↦ P (f k)}
    zero_mem' := continuous_const
    add_mem' := fun hp hq ↦ Continuous.add hp hq
    smul_mem' := fun c _ hp ↦ continuous_const.smul hp }
  suffices P ∈ R from this
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro ψ hψ
  obtain ⟨x,rfl⟩ := (Module.evalEquiv ℂ S).surjective ψ
  have e : x = 0 := by
    apply Subtype.ext
    funext a
    exact (Submodule.mem_dualAnnihilator _).mp hψ
      ((LinearMap.proj a).comp S.subtype) (h a)
  rw [e,map_zero]
  rfl

def rotate (a : K) : Module.End ℂ S where
  toFun f := ⟨fun k ↦ f.val (k*a),hr _ _ f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hr in
omit [IsTopologicalGroup L] in
theorem restrict_kernel (dl : Measure L) [IsFiniteMeasure dl] [dl.IsOpenPosMeasure]
    (hj : Continuous j) (hs : ∀ x ∈ S, Continuous x) (x : S) :
    ∃ κ : L → ℂ, Continuous κ ∧ FiniteKernel κ ∧
      ∀ P : Module.Dual ℂ S, P x = ∫ l, κ l * P (rotate hr (j l)⁻¹ x) ∂dl := by
  let T : Module.Dual ℂ S →ₗ[ℂ] (L → ℂ) :=
    ⟨⟨fun P l ↦ P (rotate hr (j l)⁻¹ x),fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  have hc (P) : Continuous (T P) :=
    weak_of_coordinates (fun l ↦ rotate hr (j l)⁻¹ x) (fun a ↦ (hs x x.property).comp (continuous_const.mul hj.inv)) P
  have : FiniteDimensional ℂ (LinearMap.range T) := T.finiteDimensional_range
  obtain ⟨_,⟨P,rfl⟩,he⟩ := QuotientDual.kernel dl (LinearMap.range T) (by
    rintro _ ⟨f,rfl⟩
    exact hc f)
  refine ⟨fun k ↦ star (T P k),(hc _).star,?_,fun Q ↦ ?_⟩
  · let Z : Module.Dual ℂ S →ₗ⋆[ℂ] (L → ℂ) := {
      toFun Q l := star (T Q l)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
    have : FiniteDimensional ℂ (LinearMap.range Z) :=
      Module.Finite.of_surjective Z.rangeRestrict (LinearMap.range_eq_top.mp Z.range_rangeRestrict)
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range Z)
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    refine ⟨P.comp (rotate hr (j l)⁻¹),?_⟩
    funext a
    change star (P (rotate hr (j l)⁻¹ (rotate hr (j a)⁻¹ x))) =
      star (P (rotate hr (j (a*l))⁻¹ x))
    rw [map_mul,mul_inv_rev]
    apply congrArg (fun y ↦ star (P y))
    apply Subtype.ext
    funext k
    exact congrArg x.val (mul_assoc k _ _)
  · have h := he (T Q) ⟨Q,rfl⟩
    change Q (rotate hr (j 1)⁻¹ x) = _ at h
    have e : rotate hr (j 1)⁻¹ x = x := by
      rw [map_one,inv_one]
      apply Subtype.ext
      funext k
      exact congrArg x.val (mul_one k)
    rw [e] at h
    exact h

end Compact
end BMSZ.Analysis.OpenCell
