import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Howe.PositiveProper
import CombUnipotent.Howe.PositiveSum
import CombUnipotent.Howe.PositiveUnique

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {N : HC s Y} {p : X →ₗ[ℂ] Y}

/-- An invariant splitting of a quotient of a module with a largest proper submodule is trivial. -/
theorem quotient_dichotomy (L : M.Parts) (hL : L.val ≠ ⊤)
    (hm : ∀ P : M.Parts, P.val ≠ ⊤ → P ≤ L)
    (hp : Function.Surjective p) (hr : HC.Respects M N p)
    {A C : Submodule ℂ Y} (ha : N.Invariant A) (hc : N.Invariant C)
    (hac : IsCompl A C) : A = ⊥ ∨ A = ⊤ := by
  by_cases hA : A = ⊤
  · exact Or.inr hA
  · by_cases hC : C = ⊤
    · left
      simpa [hC] using hac.inf_eq_bot
    · exfalso
      have hsum : A.comap p ⊔ C.comap p = ⊤ :=
        comap_sum hp hac.sup_eq_top
      exact (proper_sum (U := A.comap p) (S := C.comap p) L hL hm
        (hr.comap ha) (hr.comap hc) (proper_comap hp hA)
        (proper_comap hp hC)) hsum

end BMSZ.AC.PositiveQuotient
