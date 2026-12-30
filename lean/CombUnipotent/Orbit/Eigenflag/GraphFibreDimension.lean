import CombUnipotent.Orbit.Eigenflag.GraphProjectorMul
import CombUnipotent.Orbit.Eigenflag.GraphProjectorSum
import CombUnipotent.Orbit.Eigenflag.GraphCoordinateAction
import CombUnipotent.Orbit.Eigenflag.GraphKernelDifference
import CombUnipotent.Orbit.Eigenflag.GraphProjectorTuple
import CombUnipotent.Orbit.Eigenflag.GraphProjectorInjective
import CombUnipotent.Orbit.Eigenflag.GraphQuotientDimension
import CombUnipotent.Orbit.Eigenflag.GraphProductDimension

/-! # Fibre dimensions of a module on a product of fields -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module

variable {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M] [DecidableEq ι]
    (a : (ι → K) →ₐ[K] End K M)

/-- The action seen on the quotient by the complementary idempotent
is through the indicated evaluation, including for a zero factor. -/
theorem graph_factor_action (i : ι) (b : ι → K) (x : M) :
    a b x - b i • x ∈ LinearMap.range (1 - a (Pi.single i 1)) := by
  have hi := graph_projector_mul a i i
  rw [ite_eq_left rfl] at hi
  rw [← graph_kernel_difference _ hi,LinearMap.mem_ker,map_sub,map_smul,sub_eq_zero]
  exact DFunLike.congr_fun (graph_coordinate_action a i b) x

variable [Fintype ι]

/-- Project onto all graph summands at once, keeping the actual maps. -/
theorem graph_decomposition :
    Function.Bijective (LinearMap.pi fun i ↦ (a (Pi.single i 1)).rangeRestrict) := by
  let p : ι → End K M := fun i ↦ a (Pi.single i 1)
  refine ⟨graph_projector_injective p (graph_projector_sum a),?_⟩
  intro v
  exact ⟨∑ i, (v i).val,funext fun i ↦
    Subtype.ext (graph_projector_tuple p (graph_projector_mul a) v i)⟩

/-- Each quotient is taken on the original module. Coincident values on
the special divisor do not merge two factors after inverting the scalar. -/
theorem graph_fibre_dimension [FiniteDimensional K M] :
    finrank K M = ∑ i : ι, finrank K (M ⧸ LinearMap.range (1 - a (Pi.single i 1))) := by
  let p : ι → End K M := fun i ↦ a (Pi.single i 1)
  let e := LinearEquiv.ofBijective _ (graph_decomposition a)
  rw [graph_product_dimension p e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := graph_projector_mul a i i
  rw [ite_eq_left rfl] at hi
  exact (graph_quotient_dimension _ (graph_kernel_difference _ hi)).symm

end BMSZ.Orbit.Eigenflag
