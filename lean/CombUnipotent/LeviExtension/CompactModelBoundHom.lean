import CombUnipotent.Theory.WavefrontColumnProfiles
import CombUnipotent.Theory.FineExteriorHom

/-! # Finite multiplicity for every algebraic compact test module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open WavefrontRow.Incidence.Germs.Column
open MeasureTheory Filter Topology
open scoped Classical

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {X : Action G} {L : Subgroup G}

/-- Even a family of linear maps with no topology specified on its
source has finite multiplicity if all its members intertwine the given
finite test action. -/
theorem finite_intertwiners (hx : Admissible L X)
    (T : L → Module.End ℂ V) (P : Submodule ℂ (V →ₗ[ℂ] X.V))
    (hp : ∀ p ∈ P, ∀ (l : L) v, p (T l v) = X.act l (p v)) :
    FiniteDimensional ℂ P := by
  let b := Module.finBasis ℂ V
  let R (v : V) : (V →ₗ[ℂ] ℂ) →ₗ[ℂ] (L → ℂ) :=
    LinearMap.pi fun k ↦
      { toFun := fun f ↦ f (T k v)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
  choose Z hZ hz using fun i ↦ hx (LinearMap.range (R (b i))) inferInstance
  have h (p : P) (i) : p.val (b i) ∈ Z i := by
    apply hz i
    intro l
    refine ⟨l.toLinearMap.comp p.val,?_⟩
    funext k
    change l (p.val (T k (b i))) = l (X.act (k:L) (p.val (b i)))
    rw [hp p.val p.prop]
  let r : P →ₗ[ℂ] (∀ i, Z i) := LinearMap.pi fun i ↦
    { toFun p := ⟨p.val (b i),h p i⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  apply FiniteDimensional.of_injective r
  intro x y e
  apply Subtype.ext
  apply b.ext
  intro i
  exact congrArg Subtype.val (congrFun e i)

/-- The usual continuous Hom multiplicities follow from the
finite-dimensional coefficient formulation. -/
theorem finite_hom_of_admissible (hx : Admissible L X)
    (T : Action L) [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (FineExterior.Hom L.subtype T X) := by
  let r : FineExterior.Hom L.subtype T X →ₗ[ℂ] (T.V →ₗ[ℂ] X.V) :=
    { toFun p := p.val.toLinearMap
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h : FiniteDimensional ℂ (LinearMap.range r) := by
    apply finite_intertwiners hx T.act
    rintro _ ⟨p,rfl⟩
    exact p.prop
  apply FiniteDimensional.of_injective r.rangeRestrict
  intro p q e
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  exact LinearMap.congr_fun (congrArg Subtype.val e) v

end BMSZ.Theory.LeviExtension
