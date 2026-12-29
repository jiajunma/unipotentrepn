import CombUnipotent.Homogeneous.BundleAtlas

/-! # Regularity of the equivariant trivialization on the group -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {G : Type} [Group G] {U : Subgroup G} {B : CoordAlg ℂ G}
  {C : CoordAlg ℂ (G ⧸ U)} {n m k : ℕ}

/-- The identity coset. -/
def origin (U : Subgroup G) : G ⧸ U := ((1 : G) : G ⧸ U)

theorem origin_smul (U : Subgroup G) (x : G) : x • origin U = (x : G ⧸ U) := by
  rw [origin,coset_smul,mul_one]

theorem inv_smul_coset (U : Subgroup G) (x : G) : x⁻¹ • (x : G ⧸ U) = origin U := by
  rw [coset_smul,inv_mul_cancel]
  rfl

theorem stabilizer_fixes (u : U) : u.val • origin U = origin U := by
  rw [origin_smul,origin]
  exact QuotientGroup.eq.mpr (by rw [mul_one]; exact U.inv_mem u.property)

namespace FibreAtlas
variable {E : FibreAction U n} (L : FibreAtlas B C E)

/-- Transport from the unframed fibre over the identity coset into a chart. -/
def forward (y : G ⧸ U) (x : G) : Module.End ℂ (Vec n) :=
  (L.frame y x).symm.toLinearMap ∘ₗ E.act x (origin U)

/-- Transport from a chart to the unframed fibre over the identity coset. -/
def backward (y : G ⧸ U) (x : G) : Module.End ℂ (Vec n) :=
  E.act x⁻¹ x ∘ₗ (L.frame y x).toLinearMap

theorem forward_backward (y : G ⧸ U) (x : G) (v : Vec n) :
    L.forward y x (L.backward y x v) = v := by
  have h := E.cancel_inv x (origin U) (L.frame y x v)
  rw [origin_smul] at h
  simp [forward,backward,h]

theorem backward_forward (y : G ⧸ U) (x : G) (v : Vec n) :
    L.backward y x (L.forward y x v) = v := by
  have h := E.cancel x (origin U) v
  rw [origin_smul] at h
  simp [forward,backward,h]

theorem forward_regular (y : G ⧸ U) (x : G) (hy : (L.cut y).val x ≠ 0) :
    RegFamily B (L.forward y) x := by
  let e := L.frame (origin U) (origin U)
  have h := L.regular (origin U) y x (origin U) (L.center _) (by rwa [origin_smul])
  have hh := RegFamily.pull (y := x) h ((RegularPull.id B).pair (RegularPull.const B C (origin U)))
  have he : (fun g : G ↦ E.inCharts L.frame (origin U) y (g,origin U) ∘ₗ e.symm.toLinearMap) =
      L.forward y := by
    funext g
    apply LinearMap.ext
    intro v
    simp [FibreAction.inCharts,forward,origin_smul,e]
  rw [← he]
  exact hh.comp (RegFamily.const _ _ _)

theorem backward_regular (q : QuotientCoords U C B) (y : G ⧸ U) (x : G)
    (hy : (L.cut y).val x ≠ 0) : RegFamily B (L.backward y) x := by
  let e := L.frame (origin U) (origin U)
  have h := L.regular y (origin U) x⁻¹ x hy (by rw [inv_smul_coset]; exact L.center _)
  have hh := RegFamily.pull (y := x) h (q.group.inv.pair (orbit_projection q))
  have he : (fun g : G ↦ e.toLinearMap ∘ₗ E.inCharts L.frame y (origin U) (g⁻¹,g)) =
      L.backward y := by
    funext g
    apply LinearMap.ext
    intro v
    simp [FibreAction.inCharts,backward,origin,e]
  rw [← he]
  exact (RegFamily.const _ _ _).comp hh

end FibreAtlas

end BMSZ.Homogeneous
