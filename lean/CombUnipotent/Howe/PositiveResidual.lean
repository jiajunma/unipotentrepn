import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.PositiveDual

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}

/-- A vector has an orthogonal residual on any finite subspace. -/
theorem finite_residual [FiniteDimensional ℂ S]
    (he : ∀ x y, conj (B y x) = B x y)
    (hB : ∀ x, x ≠ 0 → 0 < (B x x).re) (x : X) :
    ∃ y ∈ S, x - y ∈ S.orthogonalBilin B := by
  obtain ⟨y, hy⟩ := (slice_onto (B := B) (S := S) hB) ((B x).comp S.subtype)
  refine ⟨(y : X), y.2, ?_⟩
  rw [Submodule.mem_orthogonalBilin]
  intro u hu
  have h : B (y : X) u = B x u :=
    DFunLike.congr_fun hy (⟨u, hu⟩ : S)
  have h' : B u (y : X) = B u x := by
    rw [← he u (y : X), ← he u x]
    exact congrArg (fun z : ℂ => conj z) h
  rw [map_sub, h', sub_self]

end BMSZ.AC.PositiveQuotient
