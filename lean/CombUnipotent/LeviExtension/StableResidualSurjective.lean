import CombUnipotent.LeviExtension.TotalFibreRelations
import CombUnipotent.LeviExtension.FibreRelationsMap
import CombUnipotent.LeviExtension.FibreZeroParameter
import CombUnipotent.LeviExtension.FibreElementRestriction

/-! # Surjective reindexing identifies the residual span -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- Surjective reindexing identifies the residual span. -/
theorem stable_residual_surjective
    (u : G → S ⊗[ℂ] X) (c d : S) (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (target u c d) M]
    (Z : Type) [AddCommGroup Z] [Module Ω Z]
    (J : Type) (e : M →ₗ[Ω] Z) (f : Dual ℂ X → J) (B : J → Z → Z)
    (he : Function.Surjective e) (hf : Function.Surjective f)
    (hnone : ∀ x : M, e (totalCoefficient u c d none • x - totalValue u₀ c₀ none • x) = 0)
    (hsome : ∀ (l : Dual ℂ X) (x : M),
      e (totalCoefficient u c d (some l) • x - totalValue u₀ c₀ (some l) • x) = B (f l) (e x)) :
    Submodule.map e (totalFibreRelations u c d u₀ c₀ M) =
      Submodule.span Ω (Set.range (fun v : J × Z ↦ B v.1 v.2)) := by
  let A : Option (Dual ℂ X) → M → M :=
    fun i x ↦ totalCoefficient u c d i • x - totalValue u₀ c₀ i • x
  let B' : Option (Dual ℂ X) → Z → Z :=
    fun i z ↦
      match i with
      | none => 0
      | some l => B (f l) z
  have hP : totalFibreRelations u c d u₀ c₀ M =
      Submodule.span Ω (Set.range (fun v : Option (Dual ℂ X) × M ↦ A v.1 v.2)) := by
    rfl
  have hA : ∀ i x, e (A i x) = B' i (e x) := by
    intro i x
    cases i with
    | none => simpa [A, B'] using hnone x
    | some l => simpa [A, B'] using hsome l x
  have hmap := fibre_relations_map e he A B' hA
  have hzero : ∀ z : Z, B' none z = 0 := by
    intro z
    rfl
  rw [← hP] at hmap
  calc
    Submodule.map e (totalFibreRelations u c d u₀ c₀ M) =
        Submodule.span Ω (Set.range (fun v : Option (Dual ℂ X) × Z ↦ B' v.1 v.2)) := hmap
    _ = Submodule.span Ω (Set.range (fun v : Dual ℂ X × Z ↦ B' (some v.1) v.2)) :=
      fibre_zero_parameter B' hzero
    _ = Submodule.span Ω (Set.range (fun v : Dual ℂ X × Z ↦ B (f v.1) v.2)) := by
      rfl
    _ = _ := fibre_element_restriction f hf B

end BMSZ.Theory.LeviExtension.Effective
