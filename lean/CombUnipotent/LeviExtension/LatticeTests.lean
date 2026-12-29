import CombUnipotent.LeviExtension.LatticeAverage

/-! # A common test on a compact orbit and on its quotient -/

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

variable [dk.IsOpenPosMeasure]

theorem return_vector (x : X) :
    ∃ k : s.realCompact → ℂ, ∃ hk : Continuous k, FiniteKernel k ∧
      weighted dk (M.reg.local_action hc) hk x = x := by
  let T := Analysis.SectionTen.HarishChandra.orbit M.onCompact x
  have : FiniteDimensional ℂ T := M.finite_orbits x
  let τ := restrictAction M.onCompact T (orbit_stable M.onCompact x)
  obtain ⟨k,hk,hf,he⟩ := type_kernel (W := T) dk τ
  refine ⟨k,hk,hf,dual_ext fun l ↦ ?_⟩
  rw [weighted_formula]
  exact (he (l.comp T.subtype) ⟨x,self_mem_orbit _ _⟩ (M.reg.weak hc x l)).symm

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]

/-- Reproduce all images of a fixed finite test in the quotient.
There is no continuity assumption on the test itself. -/
theorem return_test (L : ParameterLattice M) (τ : G →* End ℂ Y) :
    ∃ k : s.realCompact → ℂ, ∃ hk : Continuous k, FiniteKernel k ∧
      ∀ q : X →ₗ[ℂ] (L.A ⧸ L.restricted.range),
        (∀ a : L.A, q a.val = L.restricted.range.mkQ a) →
      ∀ f : Y →ₗ[ℂ] (L.A ⧸ L.restricted.range),
        (∀ g v, f (τ g v) = L.auxiliary.K g (f v)) →
      ∀ v (a : L.A), L.restricted.range.mkQ a = f v →
        q (weighted dk (M.reg.local_action hc) hk a.val) = f v := by
  obtain ⟨k,hk,hf,he⟩ := type_kernel dk (τ.comp s.realCompact.subtype)
  refine ⟨k,hk,hf,?_⟩
  intro q hq f h v a ha
  apply dual_ext
  intro l
  have eq (g : s.realCompact) :
      (l.comp f) ((τ.comp s.realCompact.subtype) g v) =
        (l.comp q) (M.onCompact g a.val) := by
    change l (f (τ g.val v)) = l (q (M.K g.val a.val))
    rw [h,← ha]
    exact congrArg l (hq ((HC.sub L.invariant).K g.val a)).symm
  have hc' : Continuous (fun g ↦ (l.comp f) ((τ.comp s.realCompact.subtype) g v)) := by
    simp_rw [eq]
    exact M.reg.weak hc _ _
  have h' := he (l.comp f) v hc'
  simp_rw [eq] at h'
  change (l.comp q) (weighted dk (M.reg.local_action hc) hk a.val) = _
  rw [weighted_formula]
  exact h'.symm

end ParameterLattice
end BMSZ.Theory.LeviExtension
