import CombUnipotent.LeviExtension.SymbolFamily

/-! # The evaluation and actions on the full parameter fibre -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.LocalEvaluation
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module Columns CompactLift

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
  [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y)

/-- Evaluation along $(1,z)$ followed by reduction at the chosen parameter.
This quotient is taken in the full local module. -/
def fullValue : Y →ₗ[ℂ] (X ⧸ E.ambient.z.range) := E.ambient.z.range.mkQ.comp E.e

theorem full_t (y : Y) : E.fullValue (t • y) = E.fullValue y := by
  rw [fullValue,LinearMap.comp_apply,E.filtration_parameter]
  rfl

theorem full_s (y : Y) : E.fullValue (Columns.s • y) = 0 := by
  rw [fullValue,LinearMap.comp_apply,E.inducing_parameter,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact ⟨E.e y,rfl⟩

theorem full_lie (a : Q.g) (y : Y) :
    E.fullValue (E.D a y) = E.ambient.fibre.D a (E.fullValue y) := by
  have h := HC.projection E.ambient.central.range
  rw [fullValue,LinearMap.comp_apply,E.lie,h.lie]
  rfl

theorem full_compact (g : G) (y : Y) :
    E.fullValue (E.ρ g y) = E.ambient.fibre.K g (E.fullValue y) := by
  have h := HC.projection E.ambient.central.range
  rw [fullValue,LinearMap.comp_apply,E.compact,h.compact]
  rfl

omit [IsScalarTower ℂ Scalars X] in
theorem zero_stable : Preserves E.D ⊥ := by
  intro a y hy
  rw [Submodule.mem_bot] at hy ⊢
  rw [hy,map_zero]

theorem full_coords {ι : Type} (d : X →ₗ[Scalars] (ι → Scalars))
    (π : Y →ₗ[Plane] (ι → Plane))
    (h : ∀ y i, d (E.e y) i = coeffMap (atFibre (π y i))) (y : Y) (i : ι) :
    MvPolynomial.eval ![1,0] (π y i) =
      E.coordinates (stable_bot E.ρ) E.zero_stable d (E.fullValue y) i :=
  E.coordinates_atZero (stable_bot E.ρ) E.zero_stable d π h y i

theorem full_onto (C : E.ambient.ConstantSections Scalars)
    {J : Type} {ι : J → Type} [∀ j, Fintype (ι j)]
    {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}
    (hx : ∀ x, ∃ j, C.e x ∈ Submodule.span Scalars (Set.range (E.column (b j)))) :
    Function.Surjective E.fullValue :=
  E.onto_of_blocks (stable_bot E.ρ) E.zero_stable C hx

end BMSZ.Theory.LeviExtension.LocalEvaluation
