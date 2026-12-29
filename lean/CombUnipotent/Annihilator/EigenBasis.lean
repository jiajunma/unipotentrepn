import CombUnipotent.Annihilator.CartanWeights

/-! # The weight decomposition read from an eigenbasis -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag
variable {ι : Type} {M : Fibre D.U} {b : Basis ι ℂ M.V} {ω : ι → B.Weight}

/-- A basis of actual weight vectors. No finiteness of the module is required. -/
def EigenBasis (B : Flag D) {M : Fibre D.U} {ι : Type} (b : Basis ι ℂ M.V)
    (ω : ι → B.Weight) : Prop :=
  ∀ i, b i ∈ B.spaceAt M (ω i)

theorem decomposition {V : Type} [AddCommGroup V] [Module ℂ V] (b : Basis ι ℂ V) (x : V) :
    ∑ i ∈ (b.repr x).support, b.repr x i • b i = x :=
  b.linearCombination_repr x

namespace EigenBasis
variable (h : B.EigenBasis (M := M) b ω)
include h

theorem on_coord (i : ι) (H : B.h) (v : M.V) :
    b.coord i (M.d (D.gen H.val) v) = ω i H * b.coord i v := by
  have e : (b.coord i).comp (M.d (D.gen H.val)) = (ω i H) • b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply,h j H,map_smul,LinearMap.smul_apply]
    by_cases he : j = i
    · rw [he]
    simp [Basis.coord_apply,he]
  exact LinearMap.congr_fun e v

theorem label {μ : B.Weight} {v : M.V} (hv : v ∈ B.spaceAt M μ)
    {i : ι} (hi : i ∈ (b.repr v).support) : ω i = μ := by
  have hn : b.coord i v ≠ 0 := Finsupp.mem_support_iff.mp hi
  apply LinearMap.ext
  intro H
  apply mul_right_cancel₀ hn
  rw [← h.on_coord i H v,hv H,map_smul,smul_eq_mul]

theorem span (μ : B.Weight) :
    B.spaceAt M μ =
      Submodule.span ℂ (Set.range fun i : {i // ω i = μ} ↦ b i.val) := by
  apply le_antisymm
  · intro v hv
    rw [← decomposition b v]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨i,h.label hv hi⟩,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi := h i.val
  rw [i.prop] at hi
  exact hi

theorem dimensions (μ : B.Weight) (hf : Finite {i // ω i = μ}) :
    FiniteDimensional ℂ (B.spaceAt M μ) ∧
      finrank ℂ (B.spaceAt M μ) = Nat.card {i // ω i = μ} := by
  let : Fintype {i // ω i = μ} := Fintype.ofFinite _
  rw [h.span μ,Nat.card_eq_fintype_card]
  exact ⟨Module.Finite.span_of_finite ℂ (Set.finite_range _),
    finrank_span_eq_card (b.linearIndependent.comp
      (fun i : {i // ω i = μ} ↦ i.val) Subtype.val_injective)⟩

end EigenBasis

end Flag
end BMSZ.Counting.Continuation.AV
