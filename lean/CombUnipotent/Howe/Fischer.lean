import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Positivity of the polar moment on homogeneous polynomials

Use pure powers of linear forms for the symmetric tensor space. A finite
set of evaluations gives the Fischer functional of a vector. Its value
after substitution by a positive endomorphism is nonnegative by the Schur
product theorem. At the identity the value is strictly positive for a
nonzero polynomial. The argument includes degree zero.
-/

noncomputable section
namespace BMSZ.Howe.Fischer
open Module Matrix
open scoped ComplexOrder ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def power (d : ℕ) (x : E) : E → ℂ := fun z ↦ ⟪x, z⟫_ℂ ^ d

def space (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (d : ℕ) :=
  Submodule.span ℂ (Set.range (power (E := E) d))

variable {d : ℕ} {f : E → ℂ}

theorem power_mem (x : E) : power d x ∈ space E d :=
  Submodule.subset_span (Set.mem_range_self x)

theorem continuous (hf : f ∈ space E d) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem g h =>
    obtain ⟨v, rfl⟩ := h
    exact (continuous_const.inner continuous_id).pow _
  | zero => exact continuous_const
  | add _ _ _ _ h g => exact h.add g
  | smul c _ _ h => exact continuous_const.smul h

section Finite
variable [FiniteDimensional ℂ E]

theorem finite (d : ℕ) : FiniteDimensional ℂ (space E d) := by
  let j : Dual ℂ E →ₗ[ℂ] (E → ℂ) :=
    ⟨⟨fun L ↦ L, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have t : FiniteDimensional ℂ (LinearMap.range j ^ d : Submodule ℂ (E → ℂ)) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp
      (inferInstance : Module.Finite ℂ (LinearMap.range j))).pow d)
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range j ^ d)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, rfl⟩
  have hv : (fun z ↦ ⟪v, z⟫_ℂ) ∈ LinearMap.range j :=
    ⟨(InnerProductSpace.toDualMap ℂ E v).toLinearMap, rfl⟩
  exact Submodule.pow_mem_pow _ hv d

theorem dual_power (L : Dual ℂ E) : (fun x ↦ L x ^ d) ∈ space E d := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  let φ : E →L[ℂ] ℂ := ⟨L, L.continuous_of_finiteDimensional⟩
  refine Submodule.subset_span ⟨(InnerProductSpace.toDual ℂ E).symm φ, ?_⟩
  funext x
  rw [power, InnerProductSpace.toDual_symm_apply]
  rfl

theorem comp (hf : f ∈ space E d) (A : E →ₗ[ℂ] E) : f ∘ A ∈ space E d := by
  induction hf using Submodule.span_induction with
  | mem g h =>
    obtain ⟨v, rfl⟩ := h
    exact dual_power ((InnerProductSpace.toDualMap ℂ E v).toLinearMap.comp A)
  | zero => exact (space E d).zero_mem
  | add _ _ _ _ h g => exact (space E d).add_mem h g
  | smul c _ _ h => exact (space E d).smul_mem c h

end Finite

/-- Include a prescribed evaluation point, with coefficient zero if
necessary. This makes the strict part of the Gram test immediate. -/
theorem expansion (hf : f ∈ space E d) (x : E) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → E) (c : ι → ℂ),
      x ∈ Set.range v ∧ ∀ z, f z = ∑ i, (⟪v i, z⟫_ℂ ^ d) * c i := by
  induction hf using Submodule.span_induction with
  | mem g h =>
    obtain ⟨y, rfl⟩ := h
    refine ⟨Bool, inferInstance, (fun b ↦ if b then y else x),
      (fun b ↦ if b then 1 else 0), ⟨false, rfl⟩, fun z ↦ ?_⟩
    simp [power]
  | zero =>
    exact ⟨Unit, inferInstance, fun _ ↦ x, fun _ ↦ 0, ⟨(), rfl⟩, fun _ ↦ by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨I, _, u, c, ⟨i, hi⟩, hu⟩ := ha
    obtain ⟨J, _, v, e, _, hv⟩ := hb
    refine ⟨I ⊕ J, inferInstance, Sum.elim u v, Sum.elim c e, ⟨Sum.inl i, hi⟩, fun z ↦ ?_⟩
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, hu, hv]
  | smul a g _ h =>
    obtain ⟨I, _, u, c, hi, hu⟩ := h
    refine ⟨I, inferInstance, u, fun i ↦ c i * a, hi, fun z ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hu, ← mul_assoc, ← Finset.sum_mul, mul_comm a]

variable {ι : Type*} [Fintype ι]

def gramPower (v : ι → E) (d : ℕ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ⟪v j, v i⟫_ℂ ^ d

omit [Fintype ι] in
theorem gram_nonneg (v : ι → E) (d : ℕ) : (gramPower v d).PosSemidef := by
  induction d with
  | zero =>
    have h : gramPower v 0 = gram ℂ (fun _ : ι ↦ (1 : ℂ)) := by
      ext i j
      simp [gramPower]
    rw [h]
    exact posSemidef_gram _ _
  | succ d ih =>
    have h := ih.hadamard (posSemidef_gram ℂ v).transpose
    simp only [gramPower, pow_succ]
    exact h

def test (v : ι → E) (c : ι → ℂ) (f : E → ℂ) : ℂ :=
  ∑ i, conj (c i) * f (v i)

theorem test_pos (hf : f ∈ space E d) (hn : f ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → E) (c : ι → ℂ), 0 < (test v c f).re ∧
      ∀ p r : E → E, (∀ x y, ⟪x, p y⟫_ℂ = ⟪r x, r y⟫_ℂ) →
        0 ≤ (test v c (f ∘ p)).re := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  obtain ⟨I, _, v, c, ⟨i, hi⟩, he⟩ := expansion hf x
  have ht (p r : E → E) (h : ∀ x y, ⟪x, p y⟫_ℂ = ⟪r x, r y⟫_ℂ) :
      test v c (f ∘ p) = star c ⬝ᵥ (gramPower (r ∘ v) d *ᵥ c) := by
    simp only [test, Function.comp_apply, he, h, gramPower, mulVec, dotProduct,
      Matrix.of_apply, Pi.star_apply, starRingEnd_apply]
  refine ⟨I, inferInstance, v, c, ?_, fun p r h ↦ ?_⟩
  · have h := ht id id (fun _ _ ↦ rfl)
    change test v c f = star c ⬝ᵥ (gramPower v d *ᵥ c) at h
    rw [h]
    apply (Complex.pos_iff.mp _).1
    have a := gram_nonneg v d
    refine (a.dotProduct_mulVec_nonneg c).lt_of_ne fun e ↦ hx ?_
    have z := congrFun (a.dotProduct_mulVec_zero_iff.mp e.symm) i
    rw [← hi, he]
    exact z
  · rw [ht p r h]
    exact (Complex.nonneg_iff.mp ((gram_nonneg _ _).dotProduct_mulVec_nonneg _)).1

end BMSZ.Howe.Fischer
