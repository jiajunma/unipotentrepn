import CombUnipotent.LeviExtension.FibreHomogeneousZero
import CombUnipotent.LeviExtension.FibreComponentChart
import CombUnipotent.LeviExtension.FibreEqualOfPieces

/-! # Detection of the graded family on the chart at filtration parameter one -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.LocalEvaluation
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module Columns CompactLift

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
  [Module Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y)

  {F : ℕ → End ℂ Y}

variable {J : Type} {ι : J → Type}
  {r : ∀ j, ι j → ℕ} {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)}
  {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}

/-- After restricting to a single shifted degree, the evaluation on the
local line is injective. No freeness of the full module is required. -/
theorem line_detect
    (hS : ∀ y, ∃ S : Finset J, ∑ j ∈ S, b j (π j y) = y)
    (hf : ∀ j n y, π j (F n y) = piece (r j) n (π j y))
    (d : ∀ j, X →ₗ[Scalars] (ι j → Scalars))
    (hπ : ∀ j y i, d j (E.e y) i = coeffMap (atFibre (π j y i)))
    (n : ℕ) (x y : Y) (h : E.e (F n x) = E.e (F n y)) :
    F n x = F n y := by
  have he : E.e (F n (x - y)) = 0 := by rw [map_sub,map_sub,h,sub_self]
  have hp (j : J) : π j (F n (x - y)) = 0 := by
    funext i
    have hc := (hπ j (F n (x - y)) i).symm
    rw [he,map_zero,hf] at hc
    rw [hf]
    have hh := fibre_component_chart (π j (x-y) i) (r j i) n hc
    have hz := fibre_homogeneous_zero _ n (component_degree _ _ _) hh
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ inducing_coordinates.nonzero)
  rw [← sub_eq_zero,← map_sub]
  obtain ⟨S,hS'⟩ := hS (F n (x-y))
  rw [← hS']
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hp,map_zero]

/-- It suffices to test an operator identity on the separate degrees in
the localized family. Evaluation on their sum alone need not detect it. -/
theorem line_ext
    (hS : ∀ y, ∃ S : Finset J, ∑ j ∈ S, b j (π j y) = y)
    (hf : ∀ j n y, π j (F n y) = piece (r j) n (π j y))
    (hs : ∀ y, ∃ n, ∑ i ∈ Finset.range n, F i y = y)
    (d : ∀ j, X →ₗ[Scalars] (ι j → Scalars))
    (hπ : ∀ j y i, d j (E.e y) i = coeffMap (atFibre (π j y i))) :
    ∀ x y : Y, (∀ n, E.e (F n x) = E.e (F n y)) → x = y :=
  fun x y h ↦ fibre_equal_of_pieces F hs fun n ↦ E.line_detect hS hf d hπ n x y (h n)

end BMSZ.Theory.LeviExtension.LocalEvaluation
