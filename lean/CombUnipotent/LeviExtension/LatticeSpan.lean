import CombUnipotent.LeviExtension.LatticeAverage

/-! # A finite module of compact averages over the coefficient ring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

open MeasureTheory Orbits Analysis.SectionTen.Moment.Fock
open Analysis.SectionTen.HarishChandra Analysis.QuotientDual

namespace ParameterLattice

variable {L : ParameterLattice M} {R : Type} [CommRing R] [Algebra ℂ R] [Module R X]
  [IsScalarTower ℂ R X] (C : L.ConstantSections R)
  [FiniteDimensional ℂ V] [TopologicalSpace s.realCompact] [IsTopologicalGroup s.realCompact]
  [CompactSpace s.realCompact] [MeasurableSpace s.realCompact] [BorelSpace s.realCompact]
  (dk : Measure s.realCompact) [IsProbabilityMeasure dk] (hc : CompactCoordinates s)
  {κ : s.realCompact → ℂ} (hk : Continuous κ)

include C in
theorem weighted_coefficient (r : R) (x : X) :
    weighted dk (M.reg.local_action hc) hk (r • x) =
      r • weighted dk (M.reg.local_action hc) hk x := by
  let T : End ℂ X := r • (LinearMap.id : End ℂ X)
  exact (weighted_intertwines dk (M.reg.local_action hc) (M.reg.local_action hc)
    hk T (fun k a ↦ (C.scalar r k.val a).symm) x).symm

variable [dk.IsMulRightInvariant] [dk.IsInvInvariant]

include C in
theorem weighted_block (hs : ClassicalCover s) (hi : FiniteTypes L.fibre.K)
    (ht : FiniteKernel κ) :
    ∃ U : Submodule R X, U.FG ∧ ∀ x, weighted dk (M.reg.local_action hc) hk x ∈ U := by
  have hf : FiniteTypes L.fibre.onCompact := L.fibre.reg.real_finiteTypes hs.sheets hi
  obtain ⟨S,hS,h⟩ := finite_orbit_averages (dk := dk)
    (L.fibre.reg.weak hc) L.fibre.finite_orbits hf hk ht
  obtain ⟨t,e⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ (S.map C.e))
  let U := Submodule.span R (t : Set X)
  have he : S.map C.e ≤ U.restrictScalars ℂ := by
    rw [← e]
    exact Submodule.span_le_restrictScalars ℂ R _
  refine ⟨U,⟨t,rfl⟩,fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span R (Set.range C.e) := C.generates.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨y,rfl⟩ := hmem
    obtain ⟨w,hw,_,hen⟩ := h y
    apply he
    refine ⟨w,hw,dual_ext fun l ↦ ?_⟩
    change (l.comp C.e) w = _
    rw [hen,weighted_formula]
    simp only [LinearMap.comp_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall
      fun k ↦ congrArg (fun z ↦ κ k * l z) (C.action k.val y))
  | zero => rw [map_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul r x _ hx =>
    rw [weighted_coefficient C dk hc hk]
    exact U.smul_mem r hx

end ParameterLattice
end BMSZ.Theory.LeviExtension
