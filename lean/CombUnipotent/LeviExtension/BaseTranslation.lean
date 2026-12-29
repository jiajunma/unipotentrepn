import CombUnipotent.Howe.Coefficient
import CombUnipotent.Howe.Average
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Left and right translations on the full compact group -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open MeasureTheory Module Analysis Analysis.OpenCell

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

def left (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] :
    K →* (C(K,ℂ) →L[ℂ] C(K,ℂ)) where
  toFun k := ContinuousMap.compCLM ℂ ℂ ⟨fun x ↦ k⁻¹*x,by fun_prop⟩
  map_one' := by
    ext f x
    change f (1⁻¹*x) = f x
    rw [inv_one,one_mul]
  map_mul' g h := by
    ext f x
    change f ((g*h)⁻¹*x) = f (h⁻¹*(g⁻¹*x))
    rw [mul_inv_rev,mul_assoc]

def right (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] :
    K →* (C(K,ℂ) →L[ℂ] C(K,ℂ)) where
  toFun k := ContinuousMap.compCLM ℂ ℂ ⟨fun x ↦ x*k,by fun_prop⟩
  map_one' := by
    ext f x
    change f (x*1) = f x
    rw [mul_one]
  map_mul' g h := by
    ext f x
    change f (x*(g*h)) = f (x*g*h)
    rw [mul_assoc]

omit [CompactSpace K] in
theorem left_apply (k : K) (f : C(K,ℂ)) (x : K) : left K k f x = f (k⁻¹*x) := rfl

omit [CompactSpace K] in
theorem right_apply (k : K) (f : C(K,ℂ)) (x : K) : right K k f x = f (x*k) := rfl

omit [CompactSpace K] in
theorem left_continuous (f : C(K,ℂ)) : Continuous fun k ↦ left K k f := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_fst.inv.mul continuous_snd)

omit [CompactSpace K] in
theorem right_continuous (f : C(K,ℂ)) : Continuous fun k ↦ right K k f := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact f.continuous.comp (continuous_snd.mul continuous_fst)

omit [CompactSpace K] in
theorem right_finite (b : C(K,ℂ)) (h : QuotientDual.FiniteKernel b) :
    FiniteDimensional ℂ (Howe.orbit (right K) b) := by
  let U := Howe.orbit (right K) b
  let W := Submodule.span ℂ (Set.range fun a : K ↦ fun k ↦ b (k*a))
  have : FiniteDimensional ℂ W := h
  let j := FunLike.coeLinearMap ℂ C(K,ℂ)
  have hj : U ≤ W.comap j := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨a,rfl⟩
  let e := (j.comp U.subtype).codRestrict W (fun x ↦ hj x.prop)
  exact FiniteDimensional.of_injective e (by
    intro f g he
    exact Subtype.ext (ContinuousMap.ext fun x ↦ congrFun (congrArg Subtype.val he) x))

end BMSZ.Theory.LeviExtension.CompactBase
