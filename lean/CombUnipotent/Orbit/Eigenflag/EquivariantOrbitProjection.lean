import CombUnipotent.Orbit.Eigenflag.CartanImage
import CombUnipotent.Orbit.Eigenflag.OrbitBaseProjection
import CombUnipotent.Orbit.Eigenflag.CartanOrbitBracket
import CombUnipotent.Orbit.Eigenflag.EquivariantRetraction
import CombUnipotent.Orbit.Eigenflag.CartanDirections

/-! # An equivariant common projection at a point in the Cartan slice -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {T : Module.End ℂ V}

/-- Restrict minus theta to the orbit tangent space. The bracket
identity uses the negative sign of theta on the base point. -/
def cartan_orbit (ht : T ∈ C.p) : Module.End ℂ (orbit_directions C T) :=
  ((-C.theta).domRestrict (orbit_directions C T)).codRestrict _ fun x ↦ by
    change -C.theta x.val ∈ orbit_directions C T
    obtain ⟨D,hD,hx⟩ := mem_directions.mp x.prop
    rw [hx,cartan_orbit_bracket ht]
    exact mem_directions.mpr ⟨C.theta D,C.theta_mem_g hD,rfl⟩

theorem cartan_orbit_sq (ht : T ∈ C.p) : Function.Involutive (cartan_orbit ht) := by
  intro x
  apply Subtype.ext
  change -C.theta (-C.theta x.val) = x.val
  rw [map_neg,C.theta_sq,neg_neg]

/-- The positive tangent space consists of brackets with the compact
Lie algebra. -/
theorem cartan_orbit_fixed_iff (ht : T ∈ C.p) (x : orbit_directions C T) :
    cartan_orbit ht x = x ↔ ∃ D ∈ C.k, x.val = ⁅D,T⁆ := by
  rw [← fixed_directions_iff ht,and_iff_right x.prop,C.mem_p,
    and_iff_right (directions_le ht.1 x.prop),Subtype.ext_iff]
  change -C.theta x.val = x.val ↔ _
  exact neg_eq_iff_eq_neg

/-- The negative tangent space consists of brackets with the
complementary eigenspace. -/
theorem cartan_orbit_negative_iff (ht : T ∈ C.p) (x : orbit_directions C T) :
    cartan_orbit ht x = -x ↔ ∃ D ∈ C.p, x.val = ⁅D,T⁆ := by
  rw [← negative_directions_iff ht,and_iff_right x.prop,C.mem_k,
    and_iff_right (directions_le ht.1 x.prop),Subtype.ext_iff]
  change -C.theta x.val = -x.val ↔ _
  exact neg_inj

/-- Average an arbitrary common orbit projection with its Cartan
conjugate. The same projection is used at every flag of the fibre. -/
theorem equivariant_orbit_projection (ht : T ∈ C.p) :
    ∃ q : C.g →ₗ[ℂ] orbit_directions C T,
      (∀ x : orbit_directions C T, q ⟨x,directions_le ht.1 x.prop⟩ = x) ∧
      ∀ y : C.g, q (cartan_matrix C y) = cartan_orbit ht (q y) := by
  obtain ⟨p,hp⟩ := orbit_base_projection_exists C T ht.1
  exact equivariant_retraction (cartan_matrix C) (cartan_orbit ht)
    (Submodule.inclusion (directions_le ht.1)) p (cartan_matrix_sq C) (cartan_orbit_sq ht)
    (fun _ ↦ rfl) hp

/-- The scalar is unchanged by the induced linear action on the
common parameter space. -/
theorem equivariant_orbit_base (ht : T ∈ C.p)
    {q : C.g →ₗ[ℂ] orbit_directions C T}
    (hq : ∀ y : C.g, q (cartan_matrix C y) = cartan_orbit ht (q y))
    (y : C.g × ℂ) :
    orbit_base_projection q (cartan_base C y) =
      (cartan_orbit ht (q y.1), y.2) :=
  Prod.ext (hq y.1) rfl

end BMSZ.Orbit.Eigenflag
