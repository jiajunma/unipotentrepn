import CombUnipotent.Analysis.IntegralCycleFamilyNilKernel

/-! # An admissibility bound on the degrees of the graded module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace NilSupport

variable {V E K G I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  [Group G] [Group K] [Fintype I] [TopologicalSpace E] [TopologicalSpace K] [MeasurableSpace K]
  {P : Paths V G I} {π : G →* (E →L[ℂ] E)} {i : K →* G} {F : Layers V E}
  (f : Layers.Good P i π F) (dk : Measure K)

variable {f dk} {κ : K → ℂ} [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [T2Space E]

omit [TopologicalSpace K] in
/-- At each degree the ordinary compact average represents the same
graded class. Test by functionals vanishing one step down. -/
theorem Reproduces.slot {z : F.sections} (h : Reproduces f dk κ (F.lower.mkQ z))
    (n : ℕ) {y : E}
    (hy : ∀ L : E →L[ℂ] ℂ, L y = ∫ k, κ k * L (π (i k)⁻¹ (z.val (n+1))) ∂dk) :
    z.val (n+1) - y ∈ F.space n := by
  have := f.finite n
  have := separating_quotient (F.space n).isClosed_of_finiteDimensional
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let T := L.comp (F.space n).mkQL
  let u := T.toLinearMap.comp ((LinearMap.proj (n+1)).comp F.sections.subtype)
  have hu : F.lower ≤ LinearMap.ker u := by
    intro w hw
    change L ((F.space n).mkQ (w.val (n+1))) = 0
    exact (congrArg L ((Submodule.Quotient.mk_eq_zero _).mpr (hw n))).trans (map_zero L)
  change T (z.val (n+1) - y) = L 0
  rw [map_sub,map_zero,sub_eq_zero,hy]
  have e := h (F.lower.liftQ u hu)
  simp only [← map_inv i]
  exact e

/-- A finite-rank kernel cannot reproduce a nonzero symbol supported
only in sufficiently large degrees. -/
theorem cutoff (f : Layers.Good P i π F) (h : QuotientDual.Admissible dk i π)
    (hc : Continuous κ) (hf : FiniteKernel κ) :
    ∃ N, ∀ x, Reproduces f dk κ x → High F N x → x = 0 := by
  obtain ⟨S,hS,hv⟩ := h κ hc hf
  let a : ℕ →o Submodule ℂ S :=
    ⟨fun n ↦ (F.space n).comap S.subtype,fun _ _ e ↦ Submodule.comap_mono (F.mono e)⟩
  obtain ⟨N,hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℂ S) a
  refine ⟨N,?_⟩
  rintro _ hx ⟨z,rfl,hz⟩
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro n
  by_cases hn : n < N
  · rw [hz (n+1) hn]
    exact (F.space n).zero_mem
  obtain ⟨y,hy,he⟩ := hv (z.val (n+1))
  have hh := hx.slot n he
  have hm : y ∈ F.space (n+1) := by
    simpa only [sub_sub_cancel] using (F.space (n+1)).sub_mem
      (z.prop.1 (n+1)) (F.mono (Nat.le_succ n) hh)
  have ha : (⟨y,hy⟩ : S) ∈ a N := by
    rw [hN (n+1) (by omega)]
    exact hm
  have hb : y ∈ F.space n := F.mono (le_of_not_gt hn) ha
  simpa only [sub_add_cancel] using (F.space n).add_mem hh hb

end NilSupport

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
