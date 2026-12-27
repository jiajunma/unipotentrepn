import CombUnipotent.Analysis.IntegralCycleFamilyParabolicCycles

/-! # Regularity on a classical group from weak second derivatives -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests _root_.BMSZ.Analysis.SectionTen.Moment
open MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open OpenCell OpenCell.Compact OpenCell.Induction
open UniformSpace Cutoff OpenCell.Closure OpenCell.Induction.Packing OpenCell.Kernel
open Diagonal.Forms

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace Family
open Moment.Cycle.Stabilizer.FamilyBounds

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

namespace Chart
open Filter ContDiff

variable {G H K : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {ρ : G →* (E →L[ℂ] E)} {d : ℝ → G}

/-- The weak second-order test on a one-parameter subgroup gives every
order, using the derivative on the same Fréchet representation. -/
theorem along (h : OpenCell.Closure.Weak (ρ ∘ d)) (hd : Direction d) :
    OpenCell.Closure.Smooth (ρ ∘ d) := by
  obtain ⟨D,hD⟩ := h.derivative
  have hd' (x : E) (L : E →L[ℂ] ℂ) (t : ℝ) := direction_derivative hd h hD x L t
  intro x L
  rw [contDiff_infty]
  intro n
  change ContDiff ℝ n (fun t ↦ L (ρ (d t) x))
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (h x L).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hd' x L t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t ↦ L (ρ (d t) x)) =
      fun t ↦ L (ρ (d t) (D x)) from funext fun t ↦ (hd' x L t).deriv]
    exact ih (D x)

omit [T2Space E] in
private theorem varying {f : ℕ → E →L[ℂ] E} {g : E →L[ℂ] E}
    (h : ∀ y, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y)))
    {x : E} {v : ℕ → E} (hv : Tendsto v atTop (𝓝 x)) :
    Tendsto (fun n ↦ f n (v n)) atTop (𝓝 (g x)) := by
  have := frechet_baire E
  have he : Equicontinuous (fun n y ↦ f n y) :=
    (PolynormableSpace.banach_steinhaus (𝓕 := f)
      (fun y ↦ (h y).isVonNBounded_range ℂ)).equicontinuous
  refine (h x).congr_uniformity ?_
  rw [tendsto_def]
  intro U hU
  filter_upwards [hv.eventually (he x U hU)] with n hn
  exact hn n

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : V → G}

/-- Strong continuity on a finite ordered product of one-parameter subgroups. -/
theorem product (h : WeakOn ρ {d | Direction d})
    (hu : Extension.Product {d | Direction d} u) (x : E) :
    Continuous fun z ↦ ρ (u z) x := by
  induction hu generalizing x with
  | unit => exact continuous_const
  | @step u hu d hd _ a ih =>
    have hc : Continuous fun t ↦ ρ (d t) x :=
      Kernel.weak_smooth_continuous (along (h d hd) hd x)
    simp only [map_mul]
    refine continuous_iff_seqContinuous.mpr ?_
    intro z y hz
    exact varying (f := fun n ↦ ρ (u (z n))) (g := ρ (u y))
      (fun w ↦ ((ih w).tendsto y).comp hz) (((hc.comp a.continuous).tendsto y).comp hz)

variable [IsTopologicalGroup G] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {B : G →* (W →L[ℝ] W)}

/-- A local product chart with a smooth matrix inverse suffices on every
connected component. -/
theorem strong (h : WeakOn ρ {d | Direction d})
    (hu : Extension.Product {d | Direction d} u) (S : Extension.MatrixFrame B u)
    (hB : Continuous B) (x : E) : Continuous fun g ↦ ρ g x := by
  obtain ⟨v,_,hv,he⟩ := S.retract hB hu.continuous hu.zero
    (hu.matrix (R := B) (fun _ hd ↦ OneParam.smooth B hB hd)).1
  have hv' : ContinuousAt (v ∘ B) 1 :=
    hv.continuousAt.comp_of_eq hB.continuousAt (map_one B)
  have h1 : ContinuousAt (fun g ↦ ρ g x) 1 := by
    refine ((product h hu x).continuousAt.comp hv').congr ?_
    filter_upwards [he] with g hg
    exact congrArg (fun t ↦ ρ t x) hg
  refine continuous_iff_continuousAt.mpr fun g ↦ ?_
  have ht : Continuous (fun a : G ↦ g⁻¹ * a) := continuous_const.mul continuous_id
  have hs := (ρ g).continuous.continuousAt.comp
    (h1.comp_of_eq ht.continuousAt (inv_mul_cancel g))
  have hm (z : G) : ρ g (ρ (g⁻¹ * z) x) = ρ z x := by
    change (ρ g * ρ (g⁻¹ * z)) x = _
    rw [← map_mul,mul_inv_cancel_left]
  simpa only [Function.comp_def,hm] using hs

end Chart

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
