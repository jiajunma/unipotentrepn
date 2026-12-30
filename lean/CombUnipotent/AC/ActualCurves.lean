import CombUnipotent.AC.VelocityTest
import CombUnipotent.AC.CompactCurves

/-! # Actual curves for the two matrix tests and their scalar derivatives -/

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

variable [FiniteDimensional ℂ V] {x p : Module.End ℂ V}

/-- Since the tangent convention uses ad x, choose initial velocity -p. -/
theorem orbit_curve (Q : ClassicalSpace V) (x : Module.End ℂ V) (hp : p ∈ Q.k) :
    ∃ c : ℂ → Module.End ℂ V, (∀ t, c t ∈ Mode.graded.orbit Q x) ∧ c 0 = x ∧
      Variation c (ClassicalSpace.PolarOrbit.Infinitesimal.ad x p) := by
  obtain ⟨g,hg,hd⟩ := curve_group (Q.k.neg_mem hp)
  refine ⟨fun t ↦ (g t).val.conj x,fun t ↦ ⟨_,(g t).prop,rfl⟩,by change (g 0).val.conj x = x;rw [hg]; rfl,?_⟩
  have h := (hd.product (Variation.const x)).product (inverse_curve hd (Q.g.neg_mem hp.1))
  simp only [hg,neg_neg,show (1 : Q.complexK).val.toLinearMap = 1 from rfl,
    show (1 : Q.complexK).val.symm.toLinearMap = 1 from rfl,
    mul_zero,add_zero,mul_one,one_mul,neg_mul,neg_add_eq_sub] at h
  exact h

theorem coset_curve (g : Q.complexK) (hp : p ∈ central Q x) :
    ∃ c : ℂ → Module.End ℂ V, (∀ t, c t ∈ coset g x) ∧ c 0 = g.val.toLinearMap ∧
      Variation c (g.val.toLinearMap * p) := by
  obtain ⟨u,hu,hd⟩ := curve_in hp
  refine ⟨fun t ↦ g.val.toLinearMap * (u t).val.toLinearMap,
    fun t ↦ ⟨u t,rfl⟩,by change _ * (u 0).val.toLinearMap = _;rw [hu]; rfl,?_⟩
  simpa only [zero_mul,zero_add] using (Variation.const g.val.toLinearMap).product hd

end BMSZ.AC.Boundary
