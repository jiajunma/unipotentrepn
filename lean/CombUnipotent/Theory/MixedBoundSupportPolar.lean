import CombUnipotent.Theory.MixedBoundGeometryGroup

/-! # Invariance of the support under the polarized action -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open _root_.ILS Orbit.MYD

variable {V G M : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
  {C : ClassicalSpace V} {s : ClassicalSpace.PolarOrbit.Cover G C}
  {t : G → M →+ M} {x : End ℂ V}

theorem moved (a : Polarized.Compatible s t)
    (hx : Moment.point x ∈ Module.support (Poly V) M) {i : V ≃ₗ[ℂ] V} (hi : i ∈ C.complexK) :
    Moment.point (i.conj x) ∈ Module.support (Poly V) M := by
  obtain ⟨g,rfl⟩ := s.onto i hi
  obtain ⟨m,hm⟩ := Module.mem_support_iff_exists_annihilator.mp hx
  refine Module.mem_support_iff_exists_annihilator.mpr ⟨t g m,fun p hp ↦ ?_⟩
  have hz := (Submodule.mem_annihilator_span_singleton _ _).mp hp
  have h := a.semi g⁻¹ p (t g m)
  rw [hz,map_zero,← a.mul,inv_mul_cancel,a.one,inv_inv] at h
  have hw := hm ((Submodule.mem_annihilator_span_singleton _ _).mpr h.symm)
  apply RingHom.mem_ker.mpr
  have hw' := RingHom.mem_ker.mp hw
  rwa [conjugate_eval] at hw'


theorem representative_support [FiniteDimensional ℂ V] {xs : DualPart}
    (a : Polarized.Compatible s t)
    (hx : Moment.point x ∈ Module.support (Poly V) M)
    (hp : x ∈ C.p) (hc : HasColumns x xs) :
    ∃ j ∈ (Cycle.orbitRanks C xs).points,
      Moment.point ((Cycle.orbitRanks C xs).matrix j) ∈ Module.support (Poly V) M := by
  obtain ⟨j,⟨i,hi,he⟩,_⟩ := Cycle.orbitRanks_unique hp hc
  exact ⟨j,j.prop,he ▸ moved a hx hi⟩

end BMSZ.Theory.MixedBound
