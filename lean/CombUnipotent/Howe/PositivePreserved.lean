import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible
import CombUnipotent.Howe.PositiveStable
import CombUnipotent.Howe.PositiveProjection

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

/-- A finite stable projection preserves the chosen finite saturation. -/
theorem projection_preserved [FiniteDimensional ℂ V] (hs : Sheet s) (hS : M.Stable S)
    (hk : ∀ k : s.realCompact, ∀ x y, B (M.K k.val x) (M.K k.val y) = B x y)
    (hR : ∀ T : Module.End ℂ X, (∀ g, Commute T (M.K g)) → ∀ x ∈ R, T x ∈ R)
    (h : IsCompl S (S.orthogonalBilin B)) {x : X} (hx : x ∈ R) :
    S.projection (S.orthogonalBilin B) h x ∈ R := by
  refine hR (S.projection (S.orthogonalBilin B) h) ?_ x hx
  intro g
  exact commute_projection h (M.K g) (fun x hx => hS g x hx)
    (fun x hx => (stable_orthogonal (B := B) (M := M) hs hS hk) g x hx)

end BMSZ.AC.PositiveQuotient
