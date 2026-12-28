import CombUnipotent.Theory.GoodIntegralJoint

/-! # Testing a compact family of values by a functional on the time interval -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open ContDiff

variable {K : Type} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]

abbrev Segment := Set.Icc (-1 : ℝ) 1
abbrev Test := C(↥Segment,ℂ) →L[ℂ] ℂ

namespace Joint
variable {C : CompactCoordinates K} {f : K → ℝ → ℂ}

def path (h : Joint C f) : C(K,C(↥Segment,ℂ)) :=
  ContinuousMap.curry ⟨fun z ↦ f z.1 z.2,
    h.continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩

theorem path_apply (h : Joint C f) (k : K) (t : ↥Segment) :
    h.path k t = f k t := rfl

theorem path_derivative (h : Joint C f) {d : ℝ → K} (hd : Direction d) (k : K) (H : Test) :
    HasDerivAt (fun s ↦ H (h.path (k*d s))) (H ((h.right_regular hd).path k)) 0 := by
  let e (t : ↥Segment) : C(↥Segment,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ t
  have a := curve e (fun _ _ q ↦ ContinuousMap.ext q)
    (f := fun s ↦ h.path (k*d s))
    ((h.right_regular hd).path.continuous.comp (continuous_const.mul hd.cont))
    (fun i s ↦ h.right_derivative hd k s i) H 0
  rw [Function.comp_apply,Pi.mul_apply,hd.zero,mul_one] at a
  exact a

theorem path_smooth (h : Joint C f) (H : Test) (n : ℕ) :
    Extension.order {d | Direction d} (fun k ↦ H (h.path k)) n := by
  induction n generalizing f with
  | zero => exact H.continuous.comp h.path.continuous
  | succ n ih =>
    refine ⟨H.continuous.comp h.path.continuous,fun d hd ↦ ?_⟩
    exact ⟨_,ih (h.right_regular hd),fun k ↦ h.path_derivative hd k H⟩

end Joint
end Directional

end BMSZ.Theory.GoodIntegral
