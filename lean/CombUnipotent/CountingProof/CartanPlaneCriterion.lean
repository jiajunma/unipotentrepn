import CombUnipotent.CountingProof.CartanPlaneActions

/-! # The Cartan criterion on the original space of Counting (6.19) -/

noncomputable section
namespace BMSZ.Counting.Standard.CartanPlane
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Standard
open BMSZ.Counting.Roots Module DualPart
open scoped Classical Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {G : Type*} [Group G] {s : Kind}

/-- The ordinary groups of the original spaces. A covering action is composed
with its projection to this group. -/
def linearImage : (f : Family) → Space V f → Subgroup (V ≃ₗ[ℂ] V)
  | .AR => fun A ↦ A.group
  | .AH => fun A ↦ A.group
  | .A | .cover => fun A ↦ A.group
  | .classical _ => fun A ↦ A.group

theorem standard_iff (k : ℕ) (f : Family) (A : Space V f)
    (H : Subgroup (linearImage f A)) :
    Test k (H.map (linearImage f A).subtype) f A ↔
      Relevant k (linearImage f A).subtype H f A :=
  test_iff _ _ _ _ _

theorem classical_original (xs : DualPart) (A : ClassicalData (badKind s) V)
    (H : Subgroup A.group) :
    Test (nb xs s) (H.map A.group.subtype) (.classical (badKind s)) A ↔
      ∃ X : Submodule ℂ V, H ≤ (MulAction.stabilizer (V ≃ₗ[ℂ] V) X).comap A.group.subtype ∧
        Isotropic A.space X ∧ finrank ℂ X = nb xs s :=
  classical_iff _ _ _ _

end BMSZ.Counting.Standard.CartanPlane

namespace BMSZ.Theory.Paper.Counting
open BMSZ.Counting BMSZ.Counting.Roots BMSZ.Counting.Standard
open BMSZ.Counting.Standard.CartanPlane

/-- Counting v4 Definition 6.10, with the bad label of (6.15).
Take k to be the bad rank and H to be the given Cartan subgroup.
The equivalence works for every subgroup and every linear action. -/
theorem definition_6_10_full {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {G : Type*} [Group G] (f : Family) (r k : ℕ)
    (A : Space V (DualGroup.badFamily r f)) (π : G →* (V ≃ₗ[ℂ] V)) (H : Subgroup G) :
    Test k (H.map π) (DualGroup.badFamily r f) A ↔
      Relevant k π H (DualGroup.badFamily r f) A :=
  test_iff _ _ _ _ _

end BMSZ.Theory.Paper.Counting
