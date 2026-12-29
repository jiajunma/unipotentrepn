import CombUnipotent.Homogeneous.FullFaithful

/-! # Short exactness is invariant under change of frame -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap
open scoped Classical

variable {K X Y : Type*} [Field K] {A : CoordAlg K X} {B : CoordAlg K Y} {x : X}
  {V W Z : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- Short exactness in vector spaces, with no choice of complementary summand. -/
def LinearShort (j : V →ₗ[K] W) (p : W →ₗ[K] Z) : Prop :=
  Function.Injective j ∧ range j = ker p ∧ Function.Surjective p

theorem LinearShort.transfer {j j' : V →ₗ[K] W} {p p' : W →ₗ[K] Z}
    (a : V ≃ₗ[K] V) (b : W ≃ₗ[K] W) (c : Z ≃ₗ[K] Z)
    (hj : ∀ x, j' (a x) = b (j x)) (hp : ∀ y, p' (b y) = c (p y))
    (h : LinearShort j p) : LinearShort j' p' := by
  obtain ⟨hi,he,hs⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro x y h
    obtain ⟨x,rfl⟩ := a.surjective x
    obtain ⟨y,rfl⟩ := a.surjective y
    rw [hj,hj] at h
    exact congrArg a (hi (b.injective h))
  · ext w
    obtain ⟨y,rfl⟩ := b.surjective w
    rw [mem_ker,hp,← map_zero c,c.injective.eq_iff,← mem_ker,← he]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨x,rfl⟩ := a.surjective x
      rw [hj] at hx
      exact ⟨x,b.injective hx⟩
    · rintro ⟨x,rfl⟩
      exact ⟨a x,hj x⟩
  · intro z
    obtain ⟨z,rfl⟩ := c.surjective z
    obtain ⟨y,rfl⟩ := hs z
    exact ⟨b y,hp y⟩

theorem LinearShort.iff_of_equiv {j j' : V →ₗ[K] W} {p p' : W →ₗ[K] Z}
    (a : V ≃ₗ[K] V) (b : W ≃ₗ[K] W) (c : Z ≃ₗ[K] Z)
    (hj : ∀ x, j' (a x) = b (j x)) (hp : ∀ y, p' (b y) = c (p y)) :
    LinearShort j p ↔ LinearShort j' p' := by
  refine ⟨transfer a b c hj hp,transfer a.symm b.symm c.symm ?_ ?_⟩
  · intro v
    rw [LinearEquiv.eq_symm_apply,← hj,LinearEquiv.apply_symm_apply]
  · intro w
    rw [LinearEquiv.eq_symm_apply,← hp,LinearEquiv.apply_symm_apply]

end BMSZ.Homogeneous
