import CombUnipotent.Analysis.NativeCompactTypes
import CombUnipotent.Analysis.IntegralFockSchrodinger

/-! # A dense polynomial model for every normalized pair -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock

open QuotientDual Module

variable {ι K G X : Type} [Group K] [TopologicalSpace K] [Group G]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

theorem PolynomialMotion.compact_orbit (r : PolynomialMotion K ι)
    (φ : Pol ι →ₗ[ℂ] X) (i : K →* G) (π : G →* (X →L[ℂ] X)) (χ : K →* ℂ)
    (he : ∀ k p, π (i k) (φ p) = χ k • φ (r.op k p)) (p : Pol ι) :
    FiniteOrbit i π (φ p) ∧ ∀ k, ∃ q, π (i k) (φ p) = φ q := by
  refine ⟨?_, fun k ↦ ⟨χ k • r.op k p, by rw [map_smul, he]⟩⟩
  obtain ⟨J, hJ, v, a, _, hv⟩ := r.finite p
  let U := Submodule.span ℂ (Set.range fun j ↦ φ (v j))
  have : FiniteDimensional ℂ U := Module.Finite.span_of_finite _ (Set.finite_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  dsimp only at hv ⊢
  rw [he, hv, map_sum]
  refine U.smul_mem _ (U.sum_mem fun j _ ↦ ?_)
  rw [map_smul]
  exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))

end BMSZ.Analysis.SectionTen.Moment.Fock

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open BMSZ.Analysis.SectionTen.Moment Fock Fock.Schrodinger
open BMSZ.ClassicalSpace MvPolynomial Module Symplectic Heisenberg QuotientDual

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

/-- The coordinates use the whole polarization. They require no descent
partition, dimension inequality or regularity assumption. -/
theorem polynomial_model :
    ∃ (ι : Type) (_ : Fintype ι)
      (α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)) (β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V))
      (R : Fock.Oscillator S.space A.space β) (φ : Pol ι →ₗ[ℂ] Model P.dim),
      Chart S.space A.space α β ∧ LinearMap.range β = S.space.polarization A.space ∧
      Function.Injective φ ∧ DenseRange φ ∧ φ 1 = Vacuum.vector P.dim ∧
      ∀ w p, φ (R.op w p) = op P.model.basis w (φ p) := by
  let W := S.space.polarization A.space
  let I := Fin (finrank ℂ W)
  let f : (I → ℂ) ≃ₗ[ℂ] W := (finBasis ℂ W).equivFun.symm
  let b := W.subtype.comp f.toLinearMap
  let a := (S.space.bilAdjoint A.space).comp b
  have ho : LinearMap.range b = W := by
    unfold b
    rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr f.surjective, Submodule.map_top,
      Submodule.range_subtype]
  have hi : Function.Injective b := W.subtype_injective.comp f.injective
  have C : Chart S.space A.space a b :=
    ⟨P.model.howe, fun z ↦ (f z).prop, hi, fun _ ↦ rfl⟩
  obtain ⟨R⟩ := Fock.Oscillator.exists_oscillator C
  obtain ⟨φ, hφ⟩ := embedding P.model.basis R (LinearMap.ker_eq_bot.mpr hi) ho
  exact ⟨I, inferInstance, a, b, R, φ, C, ho, hφ⟩

variable {ι : Type} [Fintype ι] {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
  {R : Fock.Oscillator S.space A.space β} {φ : Pol ι →ₗ[ℂ] Model P.dim}
  (hi : LinearMap.ker β = ⊥) (ho : LinearMap.range β = S.space.polarization A.space)
  (hφi : Function.Injective φ) (h1 : φ 1 = Vacuum.vector P.dim)
  (hφ : ∀ w p, φ (R.op w p) = op P.model.basis w (φ p))

include hi ho hφi h1 hφ in
theorem polynomial_orbits (p : Pol ι) :
    (FiniteOrbit A.native.K.subtype (rightAction P.ω) (φ p) ∧
      ∀ k : A.native.K, ∃ q, rightAction P.ω k.val (φ p) = φ q) ∧
    (FiniteOrbit S.native.K.subtype (Symplectic.target P.ω).act (φ p) ∧
      ∀ k : S.native.K, ∃ q, (Symplectic.target P.ω).act k.val (φ p) = φ q) := by
  obtain ⟨χ, r, _, hr, _⟩ := P.compact_source hi ho hφi h1 hφ
  obtain ⟨ψ, t, _, ht, _⟩ := P.compact_target hi ho hφi h1 hφ
  exact ⟨r.compact_orbit φ A.native.K.subtype (rightAction P.ω) χ hr p,
    t.compact_orbit φ S.native.K.subtype (Symplectic.target P.ω).act ψ ht p⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
