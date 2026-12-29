import CombUnipotent.AC.OrbitTests
import CombUnipotent.Moment.Regular

/-! # Testing compact orbits by polynomial conjugation on the matrix group -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}



variable [FiniteDimensional ℂ V]
open BMSZ.Moment (Regular)

def action (Q : ClassicalSpace V) (x y : Module.End ℂ V) : Module.End ℂ V :=
  y * x * Q.bilAdjoint Q y

theorem regular_action (Q : ClassicalSpace V) (x : Module.End ℂ V) :
    Regular (action Q x) :=
  Regular.compose (Regular.compose (Regular.linear LinearMap.id) (Regular.const x))
    (Regular.linear (Q.bilAdjoint Q))

omit [FiniteDimensional ℂ V] in
theorem regular_pull {f : Module.End ℂ V → Module.End ℂ V} (h : Regular f)
    {u : Module.End ℂ V → ℂ} (hu : u ∈ Zariski.functions (Module.End ℂ V)) :
    (fun y ↦ u (f y)) ∈ Zariski.functions (Module.End ℂ V) := by
  unfold Zariski.functions at hu
  induction hu using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨a,rfl⟩ := hp
    exact h a
  | algebraMap r => exact Zariski.constant r
  | add _ _ _ _ hp hq => exact (Zariski.functions _).add_mem hp hq
  | mul _ _ _ _ hp hq => exact (Zariski.functions _).mul_mem hp hq

theorem actual (g : Q.complexK) (x : Module.End ℂ V) :
    action Q x g.val.toLinearMap = g.val.conj x := by
  have he : g.val.symm.toLinearMap = Q.bilAdjoint Q g.val.toLinearMap := by
    apply Q.bilAdjoint_unique
    intro v w
    obtain ⟨u,rfl⟩ := g.val.surjective w
    change Q.B (g.val v) (g.val u) = Q.B v (g.val.symm (g.val u))
    rw [g.prop.1,LinearEquiv.symm_apply_apply]
  unfold action
  rw [← he]
  rfl

theorem pull_action {ι : Type} {x : Module.End ℂ V}
    {f : Module.End ℂ V → ι → ℂ} (h : Dominant (Mode.graded.orbit Q x) f) :
    Dominant (matrices Q) (fun g ↦ f (action Q x g)) := by
  intro p hp
  apply h
  rintro _ ⟨a,ha,rfl⟩
  let g : Q.complexK := ⟨a,ha⟩
  rw [show a.conj x = action Q x g.val.toLinearMap from (actual g x).symm]
  exact hp _ ⟨g,rfl⟩

theorem coset_fibre (g : Q.complexK) (x : Module.End ℂ V) :
    coset g x ⊆ {y ∈ matrices Q | action Q x y = action Q x g.val.toLinearMap} := by
  rintro _ ⟨h,rfl⟩
  let k : Q.complexK := ⟨h.val,h.prop.1⟩
  refine ⟨⟨g*k,rfl⟩,?_⟩
  change action Q x (g*k).val.toLinearMap = _
  rw [actual,actual]
  ext v
  obtain ⟨w,rfl⟩ := (g*k).val.surjective v
  rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,LinearEquiv.conj_apply_apply]
  change g.val (h.val (x w)) = g.val (x (g.val.symm (g.val (h.val w))))
  rw [LinearEquiv.symm_apply_apply,h.prop.2.commute]

end BMSZ.AC.Boundary
