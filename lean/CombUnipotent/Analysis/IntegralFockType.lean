import CombUnipotent.Analysis.IntegralFockCovariants
import CombUnipotent.Analysis.QuotientDualRank

/-! # Algebraic multiplicity on a semilinear graded module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V G : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}

variable {M K : Type*} [AddCommGroup M] [Module ℂ M] [Group K]
  {τ : K → G} {S : Submodule ℂ (K → ℂ)}

/-- All type intertwiners into the algebraic module. -/
def copies (S : Submodule ℂ (K → ℂ)) (t : K → Module.End ℂ M) :
    Submodule ℂ (S →ₗ[ℂ] M) where
  carrier := {f | ∀ k (a b : S), (∀ j, b.val j = a.val (j*k)) → f b = t k (f a)}
  zero_mem' := by intro _ _ _ _; simp
  add_mem' := by
    intro f g h h' k a b he
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,h k a b he,h' k a b he]
  smul_mem' := by
    intro c f h k a b he
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,h k a b he]

variable [Module (Poly V) M] [IsScalarTower ℂ (Poly V) M]
  {t : K → Module.End ℂ M}

omit [FiniteDimensional ℂ V] in
theorem translatable (hS : ∀ k a, a ∈ S → (fun j ↦ a (j*k)) ∈ S)
    (ht : ∀ k (p : Poly V) x, t k (p • x) = translates s p (τ k) • t k x) :
    Translatable s τ (copies S t) := by
  intro B hB p x hx he k
  apply LinearMap.ext
  intro b
  let a : S := ⟨_,hS k⁻¹ b.val b.prop⟩
  have hab (j : K) : b.val j = a.val (j*k) := by
    change b.val j = b.val (j*k*k⁻¹)
    rw [mul_inv_cancel_right]
  rw [hx k a b hab,← he]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,ht]
  exact Finset.sum_congr rfl fun y _ ↦ congrArg _ (hB y k a b hab)

variable [FiniteDimensional ℂ S]

omit [FiniteDimensional ℂ V] [Group K] in
theorem copies_noetherian [IsNoetherian (Poly V) M] :
    IsNoetherian (Poly V) (S →ₗ[ℂ] M) := by
  let b := finBasis ℂ S
  let f : (S →ₗ[ℂ] M) →ₗ[Poly V] (Fin (finrank ℂ S) → M) := {
    toFun u i := u (b i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact isNoetherian_of_injective f (fun _ _ h ↦ b.ext fun i ↦ congrFun h i)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ S] [Group K] in
theorem copies_killed {I : Ideal (Poly V)} {m : ℕ} (hm : power M I m = ⊥) :
    power (S →ₗ[ℂ] M) I m = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.smul_le.mpr
  intro p hp f _
  rw [Submodule.mem_bot]
  apply LinearMap.ext
  intro x
  exact (show p • f x ∈ (⊥ : Submodule (Poly V) M) from
    hm.le (Submodule.smul_mem_smul hp Submodule.mem_top))

theorem finite_copies [IsNoetherian (Poly V) M] {n : ℕ}
    (hj : ∀ k ∈ Q.compactGroup, ∃ g, s.rep (τ g) = k)
    (hS : ∀ k a, a ∈ S → (fun j ↦ a (j*k)) ∈ S)
    (ht : ∀ k (p : Poly V) x, t k (p • x) = translates s p (τ k) • t k x)
    (hm : power M (Polarized.output Q xs) n = ⊥) :
    FiniteDimensional ℂ (copies S t) := by
  have := copies_noetherian (M := M) (S := S) (V := V)
  exact finite hj (translatable hS ht) (copies_killed hm)

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Covariants
