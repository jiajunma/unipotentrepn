import CombUnipotent.Orbit.Eigenflag.AffineTensorFinite
import CombUnipotent.Orbit.Eigenflag.EvalNonzero
import CombUnipotent.Orbit.Eigenflag.PunctureRank

/-! # The sum of the affine dimensions on the punctured graphs -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

variable {R A B C K P N ι : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Field K] [Algebra R K] [Algebra R B] [Algebra A B] [Algebra A C]
    [AddCommGroup P] [Module A P] [AddCommGroup N] [Module A N] [Module C N]
    [IsScalarTower A C N] [Module.Finite R B] [Module.Finite A P] [Fintype ι]

/-- The characters are recovered from the algebra product and the affine
ring map. The multiplicities are computed on the given localization of
the module, also when the product has no factors. -/
theorem affine_graph_rank (e : K ⊗[R] B ≃ₐ[K] (ι → K))
    {s : A} {u : R} (hs : algebraMap A B s = algebraMap R B u)
    (hu : algebraMap R K u ≠ 0) [IsLocalization.Away s C]
    (f : P →ₗ[A] N) [IsLocalizedModule (Submonoid.powers s) f] :
    ∃ ψ : ι → C →+* K,
      (∀ i a, ψ i (algebraMap A C a) = e (1 ⊗ₜ[R] algebraMap A B a) i) ∧
      (∀ ψ' : ι → C →+* K,
        (∀ i a, ψ' i (algebraMap A C a) = e (1 ⊗ₜ[R] algebraMap A B a) i) → ψ' = ψ) ∧
      finrank K (K ⊗[R] (B ⊗[A] P)) = ∑ i, puncture_rank N (ψ i) := by
  classical
  let χ (i : ι) := (graph_coordinate_hom e i).choose
  have hχ (i : ι) (a : A) :
      χ i (algebraMap A B a) = e (1 ⊗ₜ[R] algebraMap A B a) i :=
    (graph_coordinate_hom e i).choose_spec _
  have H (i : ι) := graph_puncture_rank (C := C) (χ i) s (eval_nonzero hs hu (χ i)) f
  let ψ (i : ι) := (H i).choose
  refine ⟨ψ, fun i a ↦ ((H i).choose_spec.1 a).trans (hχ i a), ?_, ?_⟩
  · intro ψ' hψ'
    exact funext fun i ↦ (H i).choose_spec.2.1 (ψ' i) fun a ↦
      (hψ' i a).trans (hχ i a).symm
  · let _ := affine_tensor_finite (A := A) R B P
    rw [graph_tensor_rank (B ⊗[A] P) e]
    exact Finset.sum_congr rfl fun i _ ↦ (H i).choose_spec.2.2

end BMSZ.Orbit.Eigenflag
