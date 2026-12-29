import CombUnipotent.Homogeneous.JointCoefficients

/-! # Coordinates on the span of one stabilizer orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {U : Subgroup G} {ρ : G →* Module.End K V} {P : Submodule K V}

/-- Stability is required only under the stabilizer. -/
def Stable (U : Subgroup G) (ρ : G →* Module.End K V) (P : Submodule K V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ P, ρ u v ∈ P

def stabilizerSpan (U : Subgroup G) (ρ : G →* Module.End K V) (w : V) :=
  Submodule.span K (Set.range fun u : U ↦ ρ u.val w)

theorem span_contains (U : Subgroup G) (ρ : G →* Module.End K V) (w : V) :
    w ∈ stabilizerSpan U ρ w := by
  apply Submodule.subset_span
  exact ⟨1,by simp⟩

theorem span_stable (U : Subgroup G) (ρ : G →* Module.End K V) (w : V) :
    Stable U ρ (stabilizerSpan U ρ w) := by
  intro u hu v hv
  have h : stabilizerSpan U ρ w ≤ (stabilizerSpan U ρ w).comap (ρ u) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    apply Submodule.subset_span
    exact ⟨⟨u * a.val,U.mul_mem hu a.property⟩,by simp⟩
  exact h hv

/-- Choose a basis and a linear retraction onto its coordinates. -/
theorem subspace_coordinates (P : Submodule K V) [FiniteDimensional K P] :
    ∃ (n : ℕ) (i : (Fin n → K) →ₗ[K] V) (r : V →ₗ[K] (Fin n → K)),
      LinearMap.range i = P ∧ ∀ c, r (i c) = c := by
  let e := (Module.finBasis K P).equivFun.symm
  let i := P.subtype.comp e.toLinearMap
  have hi : Function.Injective i := P.subtype_injective.comp e.injective
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨_,i,r,?_,fun c ↦ DFunLike.congr_fun hr c⟩
  exact le_antisymm (by rintro _ ⟨c,rfl⟩; exact (e c).property) (by
    intro v hv
    obtain ⟨c,hc⟩ := e.surjective ⟨v,hv⟩
    exact ⟨c,congrArg Subtype.val hc⟩)

end BMSZ.Homogeneous
