import CombUnipotent.Homogeneous.OrbitFrame

/-! # Descending a finite system of invariant functions on a group -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {A : CoordAlg K G} {D : CoordAlg K H} {U : Subgroup G} {W : Subgroup H}
variable [IsAlgClosed K] [CharZero K] {ι : Type*} [Finite ι]

/-- A common multiplier from the smaller ring works for all the
invariant functions. It is nonzero somewhere above the prescribed open. -/
theorem OrbitAlgebra.multiplier (q : OrbitAlgebra U A B)
    (p : PrimeSpectrum A) (hp : p.asIdeal ∈ minimalPrimes A)
    {a : A} (ha : a ∉ p.asIdeal) (f : ι → G → K)
    (hf : ∀ i, f i ∈ B)
    (he : ∀ i x y, x⁻¹ * y ∈ U → f i x = f i y) :
    ∃ b : A, (∀ i, (fun x ↦ b.val x * f i x) ∈ A) ∧
      ∃ x, b.val x ≠ 0 ∧ a.val x ≠ 0 := by
  have := q.group.finite
  let π := Subalgebra.inclusion q.sub
  let F : ι → B := fun i ↦ ⟨f i,hf i⟩
  have hd : GoodDenominator π a 1 := fun x _ ↦ by rw [map_one]; exact one_ne_zero
  have hr (i : ι) : ConstantRatio π a 1 (F i) := by
    intro x y _ hxy
    obtain ⟨g,rfl⟩ := q.group.points x
    obtain ⟨h,rfl⟩ := q.group.points y
    rw [map_one,map_one,mul_one,one_mul]
    exact he i g h ((q.fibres _ _).mp (AlgHom.ext hxy))
  obtain ⟨b,_,u,hb,hu,y,hy⟩ := descend_ratios π a 1 p hp F
    (Subalgebra.inclusion_injective q.sub) ha hd hr
  obtain ⟨g,rfl⟩ := q.group.points y
  refine ⟨b,?_,g,hy,hb _ hy⟩
  intro i
  have h : (fun x ↦ b.val x * f i x) = (u i).val := by
    funext x
    have hw := hu (evalAt B x) i
    rw [map_one,mul_one] at hw
    exact hw
  rw [h]
  exact (u i).property

end BMSZ.Homogeneous
