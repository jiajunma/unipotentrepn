import CombUnipotent.LeviExtension.LatticeCriterion
import CombUnipotent.LeviExtension.LatticeCompact
import CombUnipotent.Analysis.IntegralTenSchur

/-! # Specializing the compact realization through a reducibility point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

open MeasureTheory Analysis.SectionTen.HarishChandra

namespace ParameterLattice

variable {L : ParameterLattice M} {R : Type} [CommRing R] [Module R X]
  (C : L.ConstantSections R) (D : L.Axis R)
  (h : ∀ v, ∃ n : ℕ, (L.z ^ n) (C.e v) ∈ L.A)

include D h in
theorem clear_sections (x : X) : ∃ n : ℕ, (L.z ^ n) x ∈ L.A := by
  have hx : x ∈ Submodule.span R (Set.range C.e) := C.generates.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ ht =>
    obtain ⟨v,rfl⟩ := ht
    exact h v
  | zero => exact ⟨0,L.A.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    refine ⟨max i j,?_⟩
    rw [map_add]
    exact L.A.add_mem (L.clear_mono (le_max_left i j) hi) (L.clear_mono (le_max_right i j) hj)
  | smul r x _ hx =>
    obtain ⟨i,hi⟩ := hx
    have he : (L.z ^ i) (r • x) = r • (L.z ^ i) x := by
      clear hi
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ',Module.End.mul_eq_comp,LinearMap.comp_apply,
          LinearMap.comp_apply,ih,D.parameter]
    exact ⟨i,he.symm ▸ D.closed r _ hi⟩

variable [FiniteDimensional ℂ V] [Algebra ℂ R] [IsScalarTower ℂ R X] [IsNoetherianRing R]
  (hs : ClassicalCover s) (hi : FiniteTypes L.fibre.K)
  (ha : WellFounded ((· > ·) : L.auxiliary.Parts → _ → Prop))

include D h hs hi ha in
theorem constant_sections_finite :
    L.auxiliary.FiniteLength ∧ (∃ n : ℕ, ∀ x, (L.z ^ n) x ∈ L.A) ∧
      L.fibre.FiniteLength ∧
      ∃ U : Submodule ℂ (X ⧸ L.z.range), L.fibre.Stable U ∧ FiniteDimensional ℂ U ∧
        ∀ x, ∃ n, x ∈ L.fibre.stage U n := by
  obtain ⟨_,_,_,_,_,hc⟩ := hs.topology
  let := borel s.realCompact
  have : BorelSpace s.realCompact := ⟨rfl⟩
  let dk : Measure s.realCompact := Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure dk := ⟨Measure.haarMeasure_self⟩
  have := Analysis.SectionTen.InductionStep.compact_right dk
  have := Analysis.Positive.ClassicalRoots.inversion dk
  have hf : FiniteTypes L.auxiliary.K := auxiliary_tests C dk hc D hs hi
  have hp := pieces_from_sections C dk hc D hs hi (clear_sections C D h)
  exact ⟨L.auxiliary.finiteLength_of_acc hs ha hf,uniform_power L hs hp ha hf,
    induced_finite L hs hp ha hf⟩

end ParameterLattice
end BMSZ.Theory.LeviExtension
