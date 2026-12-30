import CombUnipotent.Orbit.Eigenflag.ScalarKernelVanish
import CombUnipotent.Orbit.Eigenflag.ScalarCoordinateExpansion
import CombUnipotent.Orbit.Eigenflag.ScalarExpansionImage
import CombUnipotent.Orbit.Eigenflag.ScalarExpansionCancel
import CombUnipotent.Orbit.Eigenflag.TensorProjectorExpansion
import CombUnipotent.Orbit.Eigenflag.TensorProjectorInjective
import CombUnipotent.Orbit.Eigenflag.TensorProjectorSurjective
import CombUnipotent.Orbit.Eigenflag.ScaledSingleImage

/-! # Scalar specialization with power bounds on the kernel and cokernel -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (K : Type*) [Field K] [Algebra R K] (v : A →ₐ[R] (ι → R))

/-- Base change to the field evaluated on each graph. -/
def graph_evaluation : K ⊗[R] A →ₐ[K] (ι → K) :=
  AlgHom.liftEquiv R K A _ (AlgHom.pi fun i ↦
    (Algebra.ofId R K).comp ((Pi.evalAlgHom R _ i).comp v))

theorem graph_evaluation_apply (x : A) (i : ι) :
    graph_evaluation K v (1 ⊗ₜ[R] x) i = algebraMap R K (v x i) := by
  rw [graph_evaluation,AlgHom.liftEquiv_tmul,one_smul]
  rfl

/-- Invertibility of the distinguished scalar suffices. In particular one
can kill all orbit variables without flatness of the resulting map. -/
theorem graph_base_change [Finite ι] {s : R} (hs : algebraMap R K s ≠ 0)
    (hk : ∀ x, v x = 0 → ∃ n : ℕ, s ^ n • x = 0)
    (n : ℕ) (hc : ∀ y, ∃ x, v x = s ^ n • y) :
    ∃ e : K ⊗[R] A ≃ₐ[K] (ι → K), ∀ x i,
      e (1 ⊗ₜ[R] x) i = algebraMap R K (v x i) := by
  classical
  have := Fintype.ofFinite ι
  let f : A →ₗ[R] K ⊗[R] A := Algebra.TensorProduct.includeRight.toLinearMap
  let q := (graph_evaluation K v).toLinearMap
  have hq (x : A) (i : ι) : q (f x) i = algebraMap R K (v x i) :=
    graph_evaluation_apply K v x i
  have hk' (x : A) (hx : v.toLinearMap x = 0) : f x = 0 :=
    scalar_kernel_vanish s hs f x (hk x hx)
  choose b hb using fun i : ι ↦ hc (Pi.single i 1)
  have hd : algebraMap R K (s ^ n) ≠ 0 := by rw [map_pow]; exact pow_ne_zero n hs
  let u : ι → K ⊗[R] A := fun i ↦ (algebraMap R K (s ^ n))⁻¹ • f (b i)
  have hu (i : ι) : q (u i) = Pi.single i 1 := by
    refine scaled_single_image _ hd q (f (b i)) i ?_
    intro j
    rw [hq,hb]
  have hx (x : A) : f x = ∑ i, q (f x) i • u i := by
    have e := scalar_coordinate_expansion (s ^ n) v.toLinearMap b hb x
    have h := scalar_expansion_image f v.toLinearMap hk' (s ^ n) x (v x) b e
    have h' := scalar_expansion_cancel _ hd (f x) (v x) (fun i ↦ f (b i)) h
    exact h'.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hq])
  have hinj := tensor_projector_injective q u (tensor_projector_expansion q u hx)
  have hsur := tensor_projector_surjective q u hu
  exact ⟨AlgEquiv.ofBijective (graph_evaluation K v) ⟨hinj,hsur⟩,graph_evaluation_apply K v⟩

end BMSZ.Orbit.Eigenflag
