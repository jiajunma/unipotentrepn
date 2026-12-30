import CombUnipotent.LeviExtension.EffectiveOperator
import CombUnipotent.LeviExtension.EffectiveStable

/-! # The finite unit symbol on the range of evaluation -/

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

/-- The unit evaluation need only take values in regular compact functions.
Its range is stable under the effective coordinates by the two terms in the
scaled derivative. This constructs the finite module without requiring
a choice of an invariant submodule or a surjectivity assumption. -/
theorem finite_on_image (hs : ClassicalCover s) {H : Subgroup G}
    (hl : levi s E ⊓ s.realCompact ≤ H) (D : H → End ℂ N) (hi : ∀ h, Function.Injective (D h))
    (hx : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (L : Z →ₗ[ℂ] End Plane Y) (σ : Y →ₗ[ℂ] (G → N))
    (hf : ∀ y, σ y ∈ regular (CoverRing.ring s) N)
    (hw : ∀ y k (h : H), σ y (k * h.val) = D h (σ y k))
    (hk : σ.ker = (pointRelations Y).restrictScalars ℂ)
    (he : ∀ l : Coordinate V, ∃ z, ∀ y k, σ (L z y) k =
      l ((s.rep k).conj (grading hE)) • σ y k +
        (MvPolynomial.X ((l.comp (s.rep k).conj.toLinearMap).comp (middleLift hE)) :
          Poly (middle Q E)) • σ y k) :
    Module.Finite (part L) (symbolPoint L) := by
  have : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  have hu : ∀ l : Coordinate V, ∀ y ∈ σ.range,
      (fun k ↦ read l (unitSymbol hE s N k)) • y ∈ σ.range := by
    intro l
    obtain ⟨z,hz⟩ := he l
    rintro _ ⟨y,rfl⟩
    exact ⟨L z y,funext fun k ↦ (hz y k).trans (unit_action hE hx l k _).symm⟩
  let F := asUnit (unitSymbol hE s N) σ.range hu
  let f : Y →ₗ[ℂ] F :=
    { toFun := fun y ↦ ⟨σ y,y,rfl⟩
      map_add' := fun x y ↦ Subtype.ext (map_add σ x y)
      map_smul' := fun c x ↦ Subtype.ext (map_smul σ c x) }
  have ho : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := (show y.val ∈ σ.range from y.prop)
    exact ⟨x,Subtype.ext hx⟩
  have hk' : f.ker = (pointRelations Y).restrictScalars ℂ := by
    rw [← hk]
    ext y
    exact ⟨fun e ↦ congrArg (fun z : F ↦ z.val) (LinearMap.mem_ker.mp e),
      fun e ↦ LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp e))⟩
  refine operator_finite hE hs hl D hi hx hn F ?_ ?_ L f ho hk' he
  · intro x h
    obtain ⟨y,rfl⟩ := (show x ∈ σ.range from h)
    exact hf y
  · intro x h
    obtain ⟨y,rfl⟩ := (show x ∈ σ.range from h)
    exact hw y

end BMSZ.Theory.LeviExtension.Effective
