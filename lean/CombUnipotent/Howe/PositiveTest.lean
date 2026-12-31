import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.PositiveZero

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}

/-- Projection in the right orthogonal must vanish. -/
theorem mem_of_projection_test (h : IsCompl S (S.orthogonalBilin B))
    (hB : ∀ x, x ≠ 0 → 0 < (B x x).re) {x : X}
    (hx : B (S.projection (S.orthogonalBilin B) h x) x = 0) :
    x ∈ S.orthogonalBilin B := by
  have hyS : S.projection (S.orthogonalBilin B) h x ∈ S :=
    Submodule.projection_apply_mem h x
  have hcompl : x - S.projection (S.orthogonalBilin B) h x ∈
      S.orthogonalBilin B :=
    Submodule.sub_projection_mem h x
  have horth : B (S.projection (S.orthogonalBilin B) h x)
      (x - S.projection (S.orthogonalBilin B) h x) = 0 :=
    (Submodule.mem_orthogonalBilin.mp hcompl) _ hyS
  have hyy : B (S.projection (S.orthogonalBilin B) h x)
      (S.projection (S.orthogonalBilin B) h x) = 0 := by
    simpa only [map_sub, hx, zero_sub, neg_eq_zero] using horth
  have hy0 : S.projection (S.orthogonalBilin B) h x = 0 :=
    zero_of_diagonal hB hyy
  exact (Submodule.projection_apply_eq_zero_iff h).mp hy0

end BMSZ.AC.PositiveQuotient
