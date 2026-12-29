import CombUnipotent.Homogeneous.OrbitCoordinates
import CombUnipotent.Homogeneous.GlobalPolynomial

/-! # Right translates of a polynomial span a finite-dimensional space -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The cyclic translation space of a function. -/
def translateSpan (p : G → K) : Submodule K (G → K) :=
  Submodule.span K (Set.range fun g x ↦ p (x * g))

theorem mem_translate (p : G → K) : p ∈ translateSpan p :=
  Submodule.subset_span ⟨1,by simp⟩

theorem translate_le (h : GroupCoords B) {p : G → K} (hp : p ∈ B) :
    translateSpan p ≤ B.toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact h.right g hp

theorem translate_finite (h : GroupCoords B) {p : G → K} (hp : p ∈ B) :
    FiniteDimensional K (translateSpan p) := by
  obtain ⟨n,a,b,he⟩ := product_split (h.mul hp)
  let S := Set.range (fun i ↦ (a i).val)
  have := Module.Finite.span_of_finite K (show S.Finite from Set.finite_range _)
  have hl : translateSpan p ≤ Submodule.span K S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have hg : (fun x ↦ p (x * g)) = ∑ i, (b i).val g • (a i).val := by
      funext x
      rw [he x g,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _
    change (fun x ↦ p (x * g)) ∈ Submodule.span K S
    rw [hg]
    exact Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩))
  exact Module.Finite.of_injective (Submodule.inclusion hl) (Submodule.inclusion_injective hl)

/-- Right translations preserve the cyclic subspace. -/
theorem translate_stable {p f : G → K} (hf : f ∈ translateSpan p) (g : G) :
    (fun x ↦ f (x*g)) ∈ translateSpan p := by
  let r : (G → K) →ₗ[K] (G → K) := {
    toFun := fun v x ↦ v (x*g)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have hl : translateSpan p ≤ (translateSpan p).comap r := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    apply Submodule.subset_span
    exact ⟨g*a,funext fun x ↦ congrArg p (mul_assoc x g a).symm⟩
  exact hl hf

end BMSZ.Homogeneous
