import CombUnipotent.Analysis.IntegralCycleFamilyChartRegular

/-! # Native compact and target charts for the principal series -/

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
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {ρ : R.G →* (E →L[ℂ] E)} {σ : U.G →* (E →L[ℂ] E)}
  (u : F.Coordinates k)

include u in
omit [IsUniformAddGroup E] in
/-- Compact restriction separates sections and gives the Hausdorff
property even when it was omitted for the opposite space. -/
theorem separated {l : E →L[ℂ] C(R.native.K,ℂ)} {f : E → U.G → ℂ}
    (L : Values u.frame.native.large R.native.K.subtype F.ι l f)
    (h : Function.Injective L.value) : T2Space E := by
  refine T2Space.of_injective_continuous (f := l) ?_ l.continuous
  intro x y hxy
  apply h
  funext g
  have hg := u.frame.native.shift.factorization g 1
  rw [map_one,one_mul] at hg
  rw [← hg,L.left _ (u.frame.native.shift.factor g 1).prop,
    L.left _ (u.frame.native.shift.factor g 1).prop,L.compact,L.compact,hxy]

variable [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]

include u in
set_option maxHeartbeats 900000 in
/-- The compact chart used for the ambient principal series. -/
theorem compact (h : WeakOn ρ {d | Direction d}) (x : E) :
    Continuous fun a ↦ ρ (R.native.K.subtype a) x := by
  let p := u.frame.native
  have hd := (F.d k).defining u.C₀ u.C₃ (F.phase k)
  obtain ⟨v,hv,⟨hv'⟩⟩ := p.forms.compact_chart p.space p.form p.splitCoordinates.image
    u.C₃.cont continuous_subtypeVal (hd.finite.preimage Subtype.val_injective.injOn)
    p.splitCoordinates.orthogonal
  have := FiniteDimensional.completeSpace ℝ ↥(p.forms.compactTangent p.space)
  exact strong (ρ := ρ.comp R.native.K.subtype)
    (fun d hd ↦ h _ (Direction.map R.native.K.subtype continuous_subtypeVal hd))
    hv hv' (u.C₃.cont.comp continuous_subtypeVal) x

include u in
set_option maxHeartbeats 900000 in
/-- The full product chart of the target group works for any action on
a Fréchet space, in particular both scalar factors of the induction. -/
theorem target (h : WeakOn σ {d | Direction d}) (x : E) :
    Continuous fun a ↦ σ a x := by
  let p := u.frame.native
  have hj := p.splitCoordinates.middle p.space p.form
  obtain ⟨v,hv,⟨hv'⟩⟩ := p.forms.target_chart p.space hj p.form p.diagonal
    p.splitCoordinates.image u.C₃.cont F.cont (u.C₂.finite (F.phase k).target)
  have := FiniteDimensional.completeSpace ℝ ↥(Cayley.lie (p.forms.smallForm p.space) p.forms.b)
  exact strong h hv hv' u.C₂.cont x

include u in
theorem regular (h : WeakOn σ {d | Direction d}) :
    Regular U.native.K.subtype {d | Direction d} σ := by
  refine ⟨fun _ hd ↦ along (h _ hd) hd,fun x ↦ (target u h x).comp continuous_subtypeVal,?_⟩
  intro x
  rw [map_one,map_one]
  rfl

include u in
theorem restrict (h : WeakOn ρ {d | Direction d}) :
    Regular U.native.K.subtype {d | Direction d} (ρ ∘ F.ι) :=
  regular u (σ := ρ.comp F.ι) (fun _ hd ↦ h _ (Direction.map F.ι F.cont hd))

end Chart

end Family
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
