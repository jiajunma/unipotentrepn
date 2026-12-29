import CombUnipotent.Homogeneous.RestrictionAlgebra

/-! # The full stabilizer as an affine subgroup in the given coordinates -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {G H : Type*} [Group G] [Group H] {B : CoordAlg K G} {C : CoordAlg K H}
variable {A : CoordAlg K G} {D : CoordAlg K H} {U : Subgroup G} {W : Subgroup H}
variable {ι : Type*} {r : G → ι → K}

/-- The fibre at the identity is cut out by the differences of
base coordinates from their values at the identity. -/
theorem OrbitAlgebra.closed (h : OrbitAlgebra U A B) :
    ClosedCoordinates B (Subtype.val : U → G) := by
  intro y hy
  have he : evalAt A 1 = evalAt A y := by
    apply AlgHom.ext
    intro f
    let p : B := ⟨(fun x ↦ f.val x - f.val 1),
      B.sub_mem (h.sub f.property) (constant_mem B (f.val 1))⟩
    have hw := hy p (by
      intro u
      change f.val u.val - f.val 1 = 0
      have hv := h.fixed f.property 1 u
      rw [one_mul] at hv
      exact sub_eq_zero.mpr hv)
    exact (sub_eq_zero.mp hw).symm
  have hu := (h.fibres 1 y).mp he
  rw [inv_one,one_mul] at hu
  exact ⟨⟨y,hu⟩,rfl⟩

theorem GroupCoords.closed_subgroup (h : GroupCoords (symbols r))
    (U : Subgroup G) (hc : ClosedCoordinates (symbols r) (Subtype.val : U → G)) :
    GroupCoords (symbols (fun u : U ↦ r u.val)) := by
  have := h.finite
  let j := restrict_regular r (Subtype.val : U → G)
  have hf := Algebra.FiniteType.of_surjective _ (restrict_surjective r (Subtype.val : U → G))
  refine ⟨hf,h.points.restrict hc,h.separates.restrict Subtype.val_injective,?_,?_⟩
  · apply RegularPull.symbols_of
    exact fun i ↦ (h.mul.comp (j.prod j)) (symbol_mem r i)
  · apply RegularPull.symbols_of
    exact fun i ↦ (h.inv.comp j) (symbol_mem r i)

theorem OrbitAlgebra.stabilizer (q : OrbitAlgebra U A (symbols r)) :
    GroupCoords (symbols (fun u : U ↦ r u.val)) :=
  q.group.closed_subgroup U q.closed

end BMSZ.Homogeneous
