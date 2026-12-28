import CombUnipotent.Theory.GoodIntegralFullImage
import CombUnipotent.Theory.GoodIntegralSmallSections
import CombUnipotent.Theory.GoodIntegralCompactAutomatic

/-! # The actual open-orbit map before the induction formula -/

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace FullBound
open Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

open Analysis.OpenCell.Induction.Packing Analysis.OpenCell.Kernel
open Analysis.OpenCell Analysis.Positive

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
  rowUniform conjugateUniform rowGroup

variable {A : Stage} {UG RG : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {i : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup UG RG s xs q i)
  {X : Smooth A}

variable {Z} {k : Cases s xs} {u : Z.family.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {L : Sections RG} {Y : Sections UG}
open Analysis.SectionTen.Moment Orbit Orbit.MYD Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive.ClassicalRoots Analysis.RadialPolynomial
attribute [local instance] conjugateGroup

set_option maxHeartbeats 4800000 in
/-- No geometric reading of the target is used to produce this surjection. -/
theorem on_chart {Γ : Evidence UG}
    (hsetup : Setup s xs q)
    (ht : A.cycle ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : A.toClassicalGroup.CoverData)
    (ha : (assignment a (DualPart.momentDescent xs (q.1+q.2))).has X.π A.cycle)
    (r : Result X) (b : Witness X) (htop : Bar.Sobolev b) (hexp : Bar.Exponentials A)
    (hg : RadialGrowth.Uniform (RadialGrowth.weight A.native.coord) X.π)
    (hβ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < A.order)
    (hψ : u.frame.native.Natural ψ) (z : GeometryWith Z X k u ψ Γ L Y) :
    Z.family.IntegralData X.π (Bar.pair b) L Y := by
  have : CompleteSpace X.E := r.complete
  have : IsUniformAddGroup (Bar X.E) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Bar X.E) := r.complete
  have hinv (g : A.G) (x : X.E) (y : Bar X.E) :
      Bar.pair b (X.π g x) (Bar.action X g y) = Bar.pair b x y := by
    rw [(Bar.paired b).adjoint]
    change Bar.pair b ((X.π g⁻¹ * X.π g) x) y = _
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  cases z with
  | chart V₁ V₂ hpr L₁ L₂ hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂ hT₁ hT₂ hσ hπ _ =>
    let R := TargetSections.mk V₁ (NativeCoordinates.in_matrix u.first hg)
    let R' := TargetSections.mk V₂
      (NativeCoordinates.in_matrix u.first (NativeCoordinates.conjugate hg))
    have := Chart.separated u L₂ hr'
    let H := sectionOfValues u ψ L₁ _ hπ₀ hl hc₁' hs₁
    let H' := sectionOfValues u (reciprocal ψ) L₂ _ hσ₀ hr' hc₂' hs₂
    obtain ⟨hτ,hτ'⟩ := (automatic_scalar u ψ hψ.continuous).regular hψ H H'
    have wk := InfinitesimalAction.weak
      (averaged V₁.source _ (fun g y z ↦ by rw [Model.rightF,V₁.right]) hσ)
    have wk' := InfinitesimalAction.weak
      (averaged V₂.source _ (fun g y z ↦ by rw [Model.rightF,V₂.right]) hπ)
    obtain ⟨hcont,hpow,hdeck⟩ := hψ
    obtain ⟨⟨_,hc⟩,⟨_,hc'⟩⟩ :=
      Chart.controlled u hsetup ht r.genuine (Bar.paired b) Measure.haar ψ hcont hpow hdeck
    have hd := Chart.elementary u R hpr hc X.strong wk
    have hd' := Chart.elementary u R' hpr hc'
      (fun x ↦ Bar.toBar.continuous.comp (X.strong (Bar.ofBar x))) wk'
    exact Z.family.native_7_5_integral (j := Bar.inclusion b) (v := Bar.conjugate b)
      (P₁ := {d | Direction d}) k hsetup ht u ψ hcont R R' hpr L₁ L₂ hpow
      r.genuine hdeck hπ₀ hσ₀ hl hr' hc₁' hc₂' hs₁ hs₂
      (Chart.compact u hτ) (Chart.compact u hτ') hd hd' hinv (Bar.admissible r ha)
      (Bar.hilbert b) (Bar.injective b) (Bar.conjugate_injective b) (Bar.dense b)
      (Bar.conjugate_dense b) (fun l ↦ Bar.isometry b (A.native.K.subtype l))
      (Bar.source b htop) (Bar.opposite b htop) (Bar.weak_on X hexp)
      (Bar.opposite_weak (X := X) hexp) hT₁ hT₂ (fun _ hd ↦ hd)
      (Chart.regular u wk) (Chart.regular u wk') (Chart.restrict u hτ)
      (Chart.restrict u hτ').smooth X.strong (Bar.bounded b) hβ

end FullBound

end BMSZ.Theory.GoodIntegral
