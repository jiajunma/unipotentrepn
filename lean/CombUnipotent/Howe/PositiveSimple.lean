import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Howe.LieRealExtension
import CombUnipotent.Howe.PositiveSplitting
import CombUnipotent.Howe.PositiveImages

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
open Analysis.Polar.Lie Analysis.RootDensity

/-- A nonzero positive quotient with finite compact multiplicities of a module with a largest proper submodule is simple. -/
theorem simple_positive_quotient [FiniteDimensional ℂ V] [Nontrivial Y]
    (hs : Sheet s) (hf : FiniteTypes N.K)
    (L : M.Parts) (hL : L.val ≠ ⊤) (hm : ∀ P : M.Parts, P.val ≠ ⊤ → P ≤ L)
    (hp : Function.Surjective p) (hr : HC.Respects M N p) (C : Analysis.Positive.Form Y)
    (he : ∀ x y, conj (C y x) = C x y)
    (hc : ∀ x, x ≠ 0 → 0 < (C x x).re)
    (hk : ∀ k : s.realCompact, ∀ x y, C (N.K k.val x) (N.K k.val y) = C x y)
    (hl : ∀ a : real Q, ∀ x y, C (N.D (realInclusion Q a) x) y + C x (N.D (realInclusion Q a) y) = 0) :
    N.Irreducible := by
  refine ⟨inferInstance, ?_⟩
  intro A hA
  obtain ⟨hAo, hAc⟩ :=
    invariant_splitting (B := C) (M := N) (U := A) hs hf hA he hc hk hl
  exact quotient_dichotomy (M := M) (N := N) (p := p) L hL hm hp hr hA hAo hAc

end BMSZ.AC.PositiveQuotient
