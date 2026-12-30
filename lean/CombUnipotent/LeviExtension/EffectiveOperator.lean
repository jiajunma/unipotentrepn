import CombUnipotent.LeviExtension.EffectivePoint
import CombUnipotent.LeviExtension.EffectiveUnit

/-! # The unit symbol and the scaled Lie generators of the two-parameter family -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase Columns CompactLift
open Analysis.SectionTen.Moment

attribute [local instance] coeffModule

variable {G V Y Z N : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {s : Cover G Q}
  [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
  [IsScalarTower ℂ (Poly (middle Q E)) N] [Module.Finite (Poly (middle Q E)) N]
  [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  [AddCommGroup Z] [Module ℂ Z]

/-- At the unit symbol it suffices to identify each scaled derivative on
values and to check the two point relations on the section map. -/
theorem operator_finite (hs : ClassicalCover s) {H : Subgroup G}
    (hl : levi s E ⊓ s.realCompact ≤ H) (D : H → End ℂ N) (hi : ∀ h, Function.Injective (D h))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (F : Submodule (unitRing hE s N) (G → N))
    (hf : (F : Set (G → N)) ⊆ regular (CoverRing.ring s) N)
    (hw : ∀ y ∈ F, ∀ k (h : H), y (k * h.val) = D h (y k))
    (L : Z →ₗ[ℂ] End Plane Y) (σ : Y →ₗ[ℂ] F) (ho : Function.Surjective σ)
    (hk : σ.ker = (pointRelations Y).restrictScalars ℂ)
    (he : ∀ l : Coordinate V, ∃ z, ∀ y k, (σ (L z y)).val k =
      l ((s.rep k).conj (grading hE)) • (σ y).val k +
        (MvPolynomial.X ((l.comp (s.rep k).conj.toLinearMap).comp (middleLift hE)) :
          Poly (middle Q E)) • (σ y).val k) :
    Module.Finite (part L) (symbolPoint L) := by
  have : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  refine point_finite_of_entries (unitSymbol hE s N) F L σ ho hk ?_
    (unit_finite hE hs hl D hi hx hn F hf hw)
  intro l
  obtain ⟨z,hz⟩ := he l
  exact ⟨z,fun y k ↦ (hz y k).trans (unit_action hE hx l k _).symm⟩

end BMSZ.Theory.LeviExtension.Effective
