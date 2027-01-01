import CombUnipotent.CountingProof.HeckeColumn
import CombUnipotent.CountingProof.HOneVExists
import CombUnipotent.CountingProof.HOneVUnique

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The bar-fixed column is uniquely determined. -/
theorem canonical_existsUnique (y : W) : ∃! f, IsColumn cs y f := by
  obtain ⟨f, hf⟩ := canonical_exists cs y
  refine ⟨f, hf, ?_⟩
  intro g hg
  exact canonical_unique cs hg hf

end BMSZ.Counting.Hecke
