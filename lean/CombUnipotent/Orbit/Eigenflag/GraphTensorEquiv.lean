import CombUnipotent.Orbit.Eigenflag.GraphSliceRank
import CombUnipotent.Orbit.Eigenflag.GraphChangeRing
import CombUnipotent.Orbit.Eigenflag.GraphChangeScalar
import CombUnipotent.Orbit.Eigenflag.GraphEvaluation
import CombUnipotent.Orbit.Eigenflag.GraphChangeAction
import CombUnipotent.Orbit.Eigenflag.GraphChangeKernel
import CombUnipotent.Orbit.Eigenflag.GraphBalancedExtension
import CombUnipotent.Orbit.Eigenflag.GraphRecoverTensor
import CombUnipotent.Orbit.Eigenflag.GraphTensorInverses

/-! # The module fibre of an individual graph -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module
open scoped TensorProduct

variable {R A K : Type*} [CommRing R] [CommRing A] [Field K] [Algebra R A] [Algebra R K]
    (M : Type*) [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    {ι : Type*} (e : K ⊗[R] A ≃ₐ[K] (ι → K)) [DecidableEq ι]

/-- The kernel of restriction to a single product factor on the module. -/
abbrev graph_complement (i : ι) : Submodule K (K ⊗[R] M) :=
  LinearMap.range (1 - graph_base_action M e (Pi.single i 1))

set_option maxHeartbeats 800000 in
/-- Taking the graph quotient and extending coefficients along its
evaluation give the same vector space, compatibly with pure tensors. -/
theorem graph_tensor_equiv [Algebra A K] [IsScalarTower R A K] (i : ι)
    (hχ : ∀ a : A, algebraMap A K a = e (1 ⊗ₜ[R] a) i) :
    ∃ E : ((K ⊗[R] M) ⧸ graph_complement M e i) ≃ₗ[K] (K ⊗[A] M), ∀ (c : K) x,
      E ((graph_complement M e i).mkQ (c ⊗ₜ[R] x)) = c ⊗ₜ[A] x := by
  let L := graph_complement M e i
  obtain ⟨F,hF⟩ := graph_change_ring (R := R) (A := A) (K := K) M
  have ha (a : A) (u : K ⊗[R] M) :
      F (graph_base_action M e (e (1 ⊗ₜ[R] a)) u) = e (1 ⊗ₜ[R] a) i • F u := by
    induction u using TensorProduct.inductionOn with
    | tmul c x =>
      rw [graph_base_action_tmul, ← hχ]
      exact graph_change_scalar F hF a c x
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, smul_add]
  have hL : L ≤ LinearMap.ker F := by
    apply graph_change_kernel i (graph_base_action M e) F
    intro b x
    obtain ⟨z,rfl⟩ := e.surjective b
    exact graph_change_action e i _ F ha z x
  let f := L.liftQ F hL
  have hf (c : K) (x : M) : f (L.mkQ (c ⊗ₜ[R] x)) = c ⊗ₜ[A] x := hF c x
  let g : M → (K ⊗[R] M) ⧸ L := fun x ↦ L.mkQ (1 ⊗ₜ[R] x)
  have hg (x y : M) : g (x+y) = g x + g y := by
    dsimp only [g]
    rw [TensorProduct.tmul_add, map_add]
  have hs (a : A) (x : M) : g (a • x) = algebraMap A K a • g x := by
    dsimp only [g]
    rw [hχ, ← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact graph_slice_action M e i a 1 x
  obtain ⟨G,hG⟩ := graph_balanced_extension (A := A) (K := K) g hg hs
  have inv := graph_tensor_inverses L f G hf (graph_recover_tensor L G hG)
  exact ⟨LinearEquiv.ofLinearMap f G inv.1 inv.2, hf⟩

/-- The field dimension of the tensor fibre for a specified algebra map. -/
def evaluation_rank (χ : A →ₐ[R] K) : ℕ :=
  letI : Algebra A K := χ.toRingHom.toAlgebra
  finrank K (K ⊗[A] M)

/-- Evaluate at each graph, retaining the same multiplicities as in the
idempotent decomposition. The empty product is allowed. -/
theorem graph_tensor_rank [Fintype ι] [Module.Finite R M] :
    finrank K (K ⊗[R] M) = ∑ i : ι, evaluation_rank M (graph_coordinate_hom e i).choose := by
  rw [graph_slice_rank M e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let χ := (graph_coordinate_hom e i).choose
  let _ : Algebra A K := χ.toRingHom.toAlgebra
  let _ : IsScalarTower R A K :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (χ.commutes r).symm
  obtain ⟨E,_⟩ := graph_tensor_equiv M e i (graph_coordinate_hom e i).choose_spec
  exact E.finrank_eq

end BMSZ.Orbit.Eigenflag
