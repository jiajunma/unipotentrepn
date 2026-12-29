import CombUnipotent.Homogeneous.PolynomialAction

/-! # Two functions as coefficients of one vector in a common representation -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Product of representations, using the same group element on both factors. -/
def parallel (ρ : G →* Module.End K V) (τ : G →* Module.End K W) :
    G →* Module.End K (V × W) where
  toFun g := LinearMap.prodMap (ρ g) (τ g)
  map_one' := by rw [map_one,map_one]; rfl
  map_mul' x y := by rw [map_mul,map_mul]; rfl

theorem PolynomialAction.parallel {ρ : G →* Module.End K V} {τ : G →* Module.End K W}
    (hρ : PolynomialAction B ρ) (hτ : PolynomialAction B τ) :
    PolynomialAction B (parallel ρ τ) := by
  rintro ⟨v,w⟩ l
  have he : (fun g ↦ l (Homogeneous.parallel ρ τ g (v,w))) =
      (fun g ↦ (l.comp (LinearMap.inl K V W)) (ρ g v)) +
      (fun g ↦ (l.comp (LinearMap.inr K V W)) (τ g w)) := by
    funext g
    change l (ρ g v,τ g w) = l (ρ g v,0) + l (0,τ g w)
    rw [← map_add]
    simp
  rw [he]
  exact B.add_mem (hρ _ _) (hτ _ _)

/-- In a single finite-dimensional representation the two functions
are read from the same orbit vector, including at their common zeros. -/
theorem joint_coefficients (h : GroupCoords B) {p d : G → K} (hp : p ∈ B) (hd : d ∈ B) :
    let E := (translateSpan p) × (translateSpan d)
    FiniteDimensional K E ∧ ∃ (ρ : G →* Module.End K E) (w : E) (l m : Module.Dual K E),
      PolynomialAction B ρ ∧ ∀ g, l (ρ g w) = p g ∧ m (ρ g w) = d g := by
  have := translate_finite h hp
  have := translate_finite h hd
  let l : Module.Dual K (translateSpan p) :=
    (LinearMap.proj (R := K) 1).comp (translateSpan p).subtype
  let m : Module.Dual K (translateSpan d) :=
    (LinearMap.proj (R := K) 1).comp (translateSpan d).subtype
  refine ⟨inferInstance,parallel (translateAction p) (translateAction d),
    (⟨p,mem_translate p⟩,⟨d,mem_translate d⟩),l.comp (LinearMap.fst _ _ _),
    m.comp (LinearMap.snd _ _ _),(translate_regular h hp).parallel (translate_regular h hd),?_⟩
  intro g
  change p (1*g) = p g ∧ d (1*g) = d g
  rw [one_mul]
  exact ⟨rfl,rfl⟩

end BMSZ.Homogeneous
