import CombUnipotent.Analysis.IntegralCycleFamilyNilBound

/-! # Nilpotence of the invariant polynomials on a good filtration -/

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

variable {dk} [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  {p : Poly V}

include f in
/-- An invariant polynomial with zero constant term has locally
nilpotent action on every homogeneous piece. -/
theorem kills_term (ha : Layers.Admits dk i π) (hm : QuotientDual.Admissible dk i π)
    (h0 : ev 0 p = 0) (hp : ∀ k y, f.graded k (p • y) = p • f.graded k y)
    (n : ℕ) (x : F.space n) : ∃ N : ℕ, p ^ N • F.term n x = 0 := by
  have := ha.group
  have := ha.poly
  have := ha.separated
  obtain ⟨κ,hc,hf,hr⟩ := reproduces_term f ha n x
  obtain ⟨N,hN⟩ := cutoff f hm hc hf
  refine ⟨N,hN _ ?_ (high_power _ h0 N)⟩
  clear hN
  induction N with
  | zero => simpa only [pow_zero,one_smul] using hr
  | succ r ih =>
    rw [pow_succ',mul_smul]
    exact ih.mul hp

section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

private def kernels (p : R) : ℕ →o Submodule R M where
  toFun n := LinearMap.ker (p ^ n • (LinearMap.id : Module.End R M))
  monotone' n m h x hx := by
    change p ^ n • x = 0 at hx
    change p ^ m • x = 0
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm,pow_add,mul_smul,hx,smul_zero]

private theorem uniform [IsNoetherian R M] (p : R) :
    ∃ N : ℕ, ∀ x : M, (∃ n : ℕ, p ^ n • x = 0) → p ^ N • x = 0 := by
  let a : ℕ →o Submodule R M := kernels p
  obtain ⟨N,hN⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R M) a
  refine ⟨N,fun x hx ↦ ?_⟩
  obtain ⟨n,hn⟩ := hx
  change x ∈ a N
  rw [hN (max n N) (le_max_right _ _)]
  exact a.monotone (le_max_left _ _) (show x ∈ a n from hn)

end

include f in
/-- Uniform nilpotence on the whole associated graded module follows
from the ascending chain condition on its polynomial submodules. -/
theorem invariant [IsNoetherian (Poly V) F.Gr]
    (ha : Layers.Admits dk i π) (hm : QuotientDual.Admissible dk i π)
    (h0 : ev 0 p = 0) (hp : ∀ k y, f.graded k (p • y) = p • f.graded k y) :
    p ∈ (Module.annihilator (Poly V) F.Gr).radical := by
  obtain ⟨N,hN⟩ := uniform (M := F.Gr) p
  refine ⟨N,Module.mem_annihilator.mpr (fun x ↦ ?_)⟩
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  obtain ⟨m,hz⟩ := z.prop.2
  rw [F.expand z m hz,Finset.smul_sum]
  exact Finset.sum_eq_zero (fun n _ ↦ hN _ (kills_term f ha hm h0 hp n _))

end NilSupport

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
