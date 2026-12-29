import CombUnipotent.Howe.AlgebraicMotions
import CombUnipotent.Howe.AlgebraicPropagation

/-!
# Lower terms of algebraic raising operators

After removing the leading quadratic, retain the actual lower
homogeneous terms. Each term intertwines the same compact action.
-/

noncomputable section
namespace BMSZ.Howe.Coordinates
open Module Analysis.SectionTen.Moment.Fock AC.Orbits

attribute [local instance] testTopology testAdd

variable {ι E K : Type} [Fintype ι] [Group K] [TopologicalSpace K]
  [AddCommGroup E] [Module ℂ E] {P : Split E} {β : (ι → ℂ) →ₗ[ℂ] E}
  {H : ClassicalSpace E} {G : Set (End ℂ E)} {π : K →* End ℂ (Pol ι)}
  (c : Coordinates P β)

def polynomialGrade (d : ℕ) : P.Grade d ≃ₗ[ℂ] Slot ι d :=
  c.realization (φ := LinearMap.id) Function.injective_id (fun n ↦ Submodule.map_id _) d

theorem algebraic_models (s : P.Symmetry H G)
    (a : CompactMotion β LinearMap.id G (weakAction π))
    (h : ∀ n, InvariantUnder (weakAction π) (Slot ι n)) :
    s.Models h c.polynomialGrade :=
  a.models c s h Function.injective_id (fun n ↦ Submodule.map_id _)

theorem algebraic_raises (s : P.Symmetry H G) (a : CompactMotion β LinearMap.id G (weakAction π))
    (Z : Submodule ℂ (Pol ι)) (hop : ∀ q ∈ invariant G 2, ∃ A : End ℂ (Pol ι),
      Leading β A q ∧ (∀ x ∈ Z, A x ∈ Z) ∧ ∀ k p, π k (A p) = A (π k p)) :
    s.Raises c.polynomialGrade Z := by
  intro q hq d
  obtain ⟨A,ha,hs,hk⟩ := hop q hq
  refine ⟨A,hs,c.component A d,?_,?_⟩
  · exact c.component_intertwines s a
      (a.commute (A := A) (U := A) Function.injective_id (fun _ ↦ rfl) hk) d
  exact c.corrections (φ := LinearMap.id) (U := A) (D := Slot ι)
    Function.injective_id (fun n ↦ Submodule.map_id _) ha (fun _ ↦ rfl) d

end BMSZ.Howe.Coordinates
