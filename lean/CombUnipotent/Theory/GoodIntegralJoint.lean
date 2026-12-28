import CombUnipotent.Theory.GoodIntegralCoordinatesK

/-! # Closure of the joint chart condition under either directional derivative -/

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

namespace Joint

variable {C : CompactCoordinates K} {f : K → ℝ → ℂ}

def time (f : K → ℝ → ℂ) (k : K) := deriv (f k)

def right (f : K → ℝ → ℂ) (d : ℝ → K) (k : K) (t : ℝ) :=
  deriv (fun s ↦ f (k*d s) t) 0

omit [IsTopologicalGroup K] in
theorem time_regular (h : Joint C f) : Joint C (time f) := by
  intro k
  have a : ContDiff ℝ ∞ (fun z : (C.E × ℝ) × ℝ ↦ f (k*C.u z.1.1) z.2) :=
    (h k).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact a.fderiv_apply (f := fun z t ↦ f (k*C.u z.1) t)
    (g := Prod.snd) (k := fun _ ↦ 1) (n := ∞) contDiff_snd contDiff_const (by simp)

theorem time_derivative (h : Joint C f) (k : K) (t : ℝ) :
    HasDerivAt (f k) (time f k t) t := by
  have ht : ContDiff ℝ ∞ (f k) :=
    h.comp (x := fun _ ↦ k) continuous_const contDiff_const contDiff_id
  exact (ht.differentiable (by simp) t).hasDerivAt

variable {d : ℝ → K}

theorem right_regular (h : Joint C f) (hd : Direction d) : Joint C (right f d) := by
  intro k
  let x (z : (C.E × ℝ) × ℝ) := k*C.u z.1.1*d z.2
  have hc : Continuous x :=
    (continuous_const.mul (C.chart.comp (continuous_fst.comp continuous_fst))).mul
      (hd.cont.comp continuous_snd)
  have hm : ContDiff ℝ ∞ (C.R ∘ x) := by
    simp only [x,Function.comp_def,map_mul]
    exact (contDiff_const.mul (C.regular.comp (contDiff_fst.comp contDiff_fst))).mul
      ((C.line d hd).comp contDiff_snd)
  have a := h.comp hc hm (contDiff_snd.comp contDiff_fst)
  exact a.fderiv_apply (f := fun (z : C.E × ℝ) t ↦ f (k*C.u z.1*d t) z.2)
    (g := fun _ ↦ 0) (k := fun _ ↦ 1) (n := ∞) contDiff_const contDiff_const (by simp)

theorem right_derivative (h : Joint C f) (hd : Direction d) (k : K) (s t : ℝ) :
    HasDerivAt (fun r ↦ f (k*d r) t) (right f d (k*d s) t) s := by
  apply Extension.Direction.full (f := fun y ↦ f y t) (g := fun y ↦ right f d y t) hd
  intro y
  have hm : ContDiff ℝ ∞ (C.R ∘ fun r ↦ y*d r) := by
    simp only [Function.comp_def,map_mul]
    exact contDiff_const.mul (C.line d hd)
  have a := h.comp (continuous_const.mul hd.cont) hm (contDiff_const (c := t))
  exact (a.differentiable (by simp) 0).hasDerivAt

end Joint
end Directional

end BMSZ.Theory.GoodIntegral
