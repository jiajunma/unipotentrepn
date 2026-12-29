import CombUnipotent.Annihilator.RootDifference
import CombUnipotent.Annihilator.VermaEigen

/-! # Normalized weight functions from actual weight spaces -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


/-- The function is indexed with the Harish-Chandra shift. Only its
values on finite-dimensional weight spaces are used as multiplicities. -/
def profile (M : Fibre D.U) : B.Weight → ℂ :=
  fun μ ↦ finrank ℂ (B.spaceAt M (μ-R.rho))

theorem weight_indices (ν μ : B.Weight) :
    {m // ν-R.rho-R.total m = μ-R.rho} = R.Partitions [] (ν-μ) := by
  unfold Partitions
  congr 1
  funext m
  apply propext
  simp only [List.not_mem_nil,false_implies,implies_true,and_true]
  constructor
  · intro he
    rw [show ν-μ = ν-R.rho-(μ-R.rho) by abel,← he,sub_sub_cancel]
  intro he
  rw [he]
  abel

theorem profile_of_words (d : R.PositiveDirection) {ν : B.Weight} {M : Fibre D.U}
    {v : M.V} (h : R.relations ν ≤ PBW.relations M v) (e : R.WordBasis M v)
    (μ : B.Weight) :
    FiniteDimensional ℂ (B.spaceAt M (μ-R.rho)) ∧
      R.profile M μ = R.partitionFunction ν μ := by
  obtain ⟨b,hb⟩ := R.of_words h e
  have hf : Finite {m // ν-R.rho-R.total m = μ-R.rho} := by
    rw [R.weight_indices]
    exact R.finite_partitions d _ _
  obtain ⟨fd,he⟩ := hb.dimensions (μ-R.rho) hf
  exact ⟨fd,by rw [profile,partitionFunction,he,R.weight_indices]⟩

theorem delta_of_words (d : R.PositiveDirection) {ν : B.Weight} {M : Fibre D.U}
    {v : M.V} (h : R.relations ν ≤ PBW.relations M v) (e : R.WordBasis M v)
    (μ : B.Weight) :
    R.denominator (R.profile M) μ = if μ = ν then 1 else 0 := by
  have he := funext (fun τ ↦ (R.profile_of_words d h e τ).2)
  rw [he,R.denominator_partition d]
end Flag.Roots
end BMSZ.Counting.Continuation.AV
