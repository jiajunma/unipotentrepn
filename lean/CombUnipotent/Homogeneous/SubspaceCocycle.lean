import CombUnipotent.Homogeneous.StabilizerSpan

/-! # The cocycle in stabilizer coordinates and its polynomial extension -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {U : Subgroup G} {ρ : G →* Module.End K V} {P : Submodule K V}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (i : (ι → K) →ₗ[K] V)
  (r : V →ₗ[K] (ι → K)) (hi : LinearMap.range i = P) (hr : ∀ c, r (i c) = c)

/-- This is a polynomial matrix even away from pairs over one point.
Its composition law is needed only on the fibres. -/
def restrictedMatrix (ρ : G →* Module.End K V) (g h : G) : Matrix ι ι K :=
  LinearMap.toMatrix' (r.comp ((ρ (g⁻¹ * h)).comp i))

theorem restricted_apply (g h : G) (v : ι → K) :
    (restrictedMatrix i r ρ g h).mulVec v = r (ρ (g⁻¹ * h) (i v)) :=
  LinearMap.toMatrix'_mulVec _ _

theorem restricted_poly (h : GroupCoords B) (hρ : PolynomialAction B ρ) (a b : ι) :
    (fun p : G × G ↦ restrictedMatrix i r ρ p.1 p.2 a b) ∈ productRing B B := by
  simp only [restrictedMatrix,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
  exact h.quotient (hρ (i (Pi.single b 1)) ((LinearMap.proj a).comp r))

include hr in
theorem restricted_one (ρ : G →* Module.End K V) (g : G) :
    restrictedMatrix i r ρ g g = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [restricted_apply,inv_mul_cancel,map_one,Matrix.one_mulVec]
  exact hr _

include hi hr in
theorem restricted_lift (hP : Stable U ρ P) {g h : G} (hgh : g⁻¹ * h ∈ U) (v : ι → K) :
    i ((restrictedMatrix i r ρ g h).mulVec v) = ρ (g⁻¹*h) (i v) := by
  have he : ρ (g⁻¹*h) (i v) ∈ LinearMap.range i := by
    rw [hi]
    exact hP _ hgh _ (hi ▸ LinearMap.mem_range_self i v)
  obtain ⟨c,hc⟩ := he
  rw [restricted_apply,← hc,hr]

include hi hr in
theorem restricted_mul (hP : Stable U ρ P) (x y z : G) (hyz : y⁻¹ * z ∈ U) :
    restrictedMatrix i r ρ x y * restrictedMatrix i r ρ y z = restrictedMatrix i r ρ x z := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec,restricted_apply,restricted_lift i r hi hr hP hyz,
    ← mul_apply_eq_comp,← map_mul,mul_assoc,mul_inv_cancel_left,restricted_apply]

end BMSZ.Homogeneous
