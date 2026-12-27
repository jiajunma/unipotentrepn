import CombUnipotent.Analysis.IntegralCycleFamilyWeakExtension

/-! # Stability of the orbit domain and additivity on finite sums -/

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

namespace Weak

variable {V G I K N : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q}
  {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (Poly V) (M i)]
  [∀ i, Module ℂ (M i)] [∀ i, IsScalarTower ℂ (Poly V) (M i)]
  [AddCommGroup N] [Module (Poly V) N] [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  (e : N ≃ₗ[Poly V] (∀ i, M i)) [Fintype I]
  {ρ : K → G} {t : K → N →+ N} {v : ∀ i, K → M i →+ M i}
  {xs : DualPart}

/-- A finite sum is still supported on the same orbit closure. -/
theorem valid_sum [FiniteDimensional ℂ V] [IsNoetherian (Poly V) N]
    (h : ∀ i, Valid s ρ xs (v i))
    (he : ∀ i k x, e (t k x) i = v i k (e x i)) :
    Valid s ρ xs t := by
  have hh := fun i ↦ (Cycle.valid_iff.mp (h i)).2
  refine Cycle.valid_iff.mpr ⟨inferInstance,?_,extends_sum e (fun i ↦ (hh i).2) he⟩
  choose n hn using fun i ↦ (hh i).1
  obtain ⟨r,hr⟩ := (Set.finite_range n).bddAbove
  refine ⟨r,Cycle.power_iff.mpr ?_⟩
  intro p hp
  apply Module.mem_annihilator.mpr
  intro x
  apply e.injective
  funext i
  rw [map_smul,map_zero,Pi.smul_apply]
  have hI := Ideal.pow_le_pow_right (I := output Q xs) (hr (Set.mem_range_self i))
  exact Module.mem_annihilator.mp ((Cycle.power_iff.mp (hn i)) (hI hp)) (e x i)

theorem sum_formula [FiniteDimensional ℂ V] [IsNoetherian (Poly V) N]
    {B : Type} [AddCommGroup B] [PartialOrder B]
    (C : Moment.Associated.{0} (Poly V) K B)
    (hd : HasDomain C s ρ xs)
    (h : ∀ i, C.valid (v i))
    (he : ∀ i k x, e (t k x) i = v i k (e x i)) :
    C.valid t ∧ C.value t = ∑ i, C.value (v i) := by
  have hv := (hd _).mpr (valid_sum e (fun i ↦ (hd _).mp (h i)) he)
  refine ⟨hv,value_sum C v Finset.univ hv
    (fun i ↦ (LinearMap.proj i).comp e.toLinearMap) he ?_ ?_⟩
  · intro x hx
    apply e.injective
    rw [map_zero]
    exact funext fun i ↦ hx i (Finset.mem_univ i)
  intro i _ y
  refine ⟨e.symm (Pi.single i y),?_,?_⟩
  · change e (e.symm _) i = _
    rw [LinearEquiv.apply_symm_apply,Pi.single_eq_same]
  intro j _ hj
  change e (e.symm _) j = _
  rw [LinearEquiv.apply_symm_apply,Pi.single_eq_of_ne hj]

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
