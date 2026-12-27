import CombUnipotent.Analysis.IntegralTenMetricUnique

/-! # Extending proportionality and identifying the radicals -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type u} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}

variable {C : Form X}
namespace Metric

variable (b : UnitaryForm (fun g ↦ t g) B) (c : UnitaryForm (fun g ↦ t g) C)

omit [TopologicalSpace X] in
theorem kernels (z : ℂ) (hz : z ≠ 0) (he : ∀ x y, C x y = z * B x y) :
    B.flip.ker = C.flip.ker := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.ext_iff,LinearMap.ext_iff]
  simp only [LinearMap.flip_apply,LinearMap.zero_apply,he,mul_eq_zero,hz,false_or]

variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {P Q : Form (CompletedTensor X Y)}

theorem extend (z : ℂ)
    (hp : Continuous fun a : CompletedTensor X Y × CompletedTensor X Y ↦ P a.1 a.2)
    (hq : Continuous fun a : CompletedTensor X Y × CompletedTensor X Y ↦ Q a.1 a.2)
    (h : ∀ x y u v, Q (pureTensor x y) (pureTensor u v) =
      z * P (pureTensor x y) (pureTensor u v)) :
    ∀ x y, Q x y = z * P x y := by
  intro x y
  refine CompletedTensor.induct (P := fun x ↦ Q x y = z * P x y) x ?_ ?_ ?_
  · exact isClosed_eq (hq.comp (continuous_id.prodMk continuous_const))
      (continuous_const.mul (hp.comp (continuous_id.prodMk continuous_const)))
  · intro u v
    refine CompletedTensor.induct
      (P := fun y ↦ Q (pureTensor u v) y = z * P (pureTensor u v) y) y ?_ (h u v) ?_
    · exact isClosed_eq (hq.comp (continuous_const.prodMk continuous_id))
        (continuous_const.mul (hp.comp (continuous_const.prodMk continuous_id)))
    · intro a b ha hb
      rw [map_add,map_add,ha,hb,mul_add]
  · intro a b ha hb
    rw [map_add Q,map_add P,LinearMap.add_apply,LinearMap.add_apply,ha,hb,mul_add]

end Metric

end InductionStep

end BMSZ.Analysis.SectionTen
