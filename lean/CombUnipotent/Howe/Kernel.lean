import CombUnipotent.Howe.Coherent

/-!
# Operators and their polynomial kernels

Evaluating on a coherent vector and then at the output variable
identifies all linear maps between the two grades with the polynomial
functions of the corresponding bidegree. No choice of an orthogonal
basis or a measure enters this identification.
-/

noncomputable section
namespace BMSZ.Howe.Split
open Module
variable {E : Type*} [AddCommGroup E] [Module ℂ E] (P : Split E) (H : ClassicalSpace E)

def kernel (i j : ℕ) : (P.Grade i →ₗ[ℂ] P.Grade j) →ₗ[ℂ] (E → ℂ) where
  toFun T := fun z ↦ (T (P.vector H i z)).val z
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

variable {i j : ℕ}

theorem kernel_eval (T : P.Grade i →ₗ[ℂ] P.Grade j) (x y : E) :
    P.kernel H i j T (P.pos x + P.neg y) = (T (P.vector H i x)).val y := by
  change (T (P.vector H i (P.pos x + P.neg y))).val _ = _
  rw [P.vector_pos H (P.pos_sum x y)]
  exact side_ext (T _).prop (P.neg_sum x y)

variable [FiniteDimensional ℂ E]

theorem kernel_grade (T : P.Grade i →ₗ[ℂ] P.Grade j) : P.kernel H i j T ∈ P.bigrade i j := by
  have : FiniteDimensional ℂ (P.Grade j) := side_finite _ _
  let b := finBasis ℂ (P.Grade j)
  let L := fun k ↦ (b.coord k).comp T
  have e : P.kernel H i j T = ∑ k, (fun x ↦ L k (P.vector H i x)) * (b k).val := by
    funext x
    let ev : Dual ℂ (P.Grade j) := (LinearMap.proj x).comp (P.Grade j).subtype
    have he := congrArg ev (b.sum_repr (T (P.vector H i x)))
    rw [map_sum] at he
    simp_rw [map_smul] at he
    rw [Finset.sum_apply]
    exact he.symm
  rw [e]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.mul_mem_mul (P.vector_coefficient H i (L k)) (b k).prop

variable {P H} (hp : P.Paired H)

include hp

theorem kernel_injective (i j : ℕ) : Function.Injective (P.kernel H i j) := by
  intro T U h
  apply LinearMap.ext_on_range (vector_span hp i)
  intro x
  apply Subtype.ext
  funext y
  rw [← P.kernel_eval H T, ← P.kernel_eval H U, h]

theorem kernel_range (i j : ℕ) : LinearMap.range (P.kernel H i j) = P.bigrade i j := by
  refine le_antisymm ?_ (Submodule.mul_le.mpr ?_)
  · rintro _ ⟨T, rfl⟩
    exact P.kernel_grade H T
  intro f hf g hg
  rw [side_span] at hf
  induction hf using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨L, rfl⟩ := hh
    obtain ⟨y, he⟩ := input_functional hp L
    let ev : Dual ℂ (P.Grade i) := (LinearMap.proj y).comp (P.Grade i).subtype
    refine ⟨ev.smulRight (⟨g, hg⟩ : P.Grade j), ?_⟩
    funext x
    change H.B (P.neg y) (P.pos x) ^ i * g x = L (P.pos x) ^ i * g x
    rw [he]
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

end BMSZ.Howe.Split
