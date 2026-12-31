import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Howe.PositiveOrbit
import CombUnipotent.Howe.PositiveComplement
import CombUnipotent.Howe.PositivePreserved
import CombUnipotent.Howe.PositiveTest

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

/-- A residual orthogonal on a finite saturation is orthogonal on the original subspace. -/
theorem orthogonal_from_slice [FiniteDimensional ℂ V] (hs : Sheet s) (hU : M.Stable U)
    (he : ∀ x y, conj (B y x) = B x y)
    (hB : ∀ x, x ≠ 0 → 0 < (B x x).re)
    (hk : ∀ k : s.realCompact, ∀ x y,
      B (M.K k.val x) (M.K k.val y) = B x y)
    (hR : ∀ T : Module.End ℂ X, (∀ g, Commute T (M.K g)) →
      ∀ x ∈ R, T x ∈ R)
    {x : X} (hx : x ∈ R)
    (h : x ∈ (R ⊓ U).orthogonalBilin B) :
    x ∈ U.orthogonalBilin B := by
  rw [Submodule.mem_orthogonalBilin]
  intro u hu
  obtain ⟨S, hS, hfd, hSU, huS⟩ := finite_inside (U := U) hU hu
  letI : FiniteDimensional ℂ S := hfd
  have hc : IsCompl S (S.orthogonalBilin B) :=
    finite_complement (S := S) he hB
  have hpS := Submodule.projection_apply_mem hc x
  have hpR := projection_preserved (S := S) (R := R) hs hS hk hR hc hx
  have hpRU : S.projection (S.orthogonalBilin B) hc x ∈ R ⊓ U :=
    ⟨hpR, hSU hpS⟩
  have hpx : B (S.projection (S.orthogonalBilin B) hc x) x = 0 :=
    (Submodule.mem_orthogonalBilin.mp h) _ hpRU
  have hxS : x ∈ S.orthogonalBilin B :=
    mem_of_projection_test (S := S) hc hB hpx
  exact (Submodule.mem_orthogonalBilin.mp hxS) u huS

end BMSZ.AC.PositiveQuotient
