import CombUnipotent.Homogeneous.BundleComposition

/-! # Automatic regularity of equivariant bundle morphisms in every pair of charts -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

namespace Bundle
variable {E F H J : Bundle U r C}

namespace Hom

variable (f : E.Hom F)

def inCharts (y : E.point) (z : F.point) (t : E.point) : E.space →ₗ[ℂ] F.space :=
  (F.atlas.frame z (f.target t)).symm.toLinearMap ∘ₗ f.app t ∘ₗ
    (E.atlas.frame y t).toLinearMap

theorem lift_formula (x : G) (v : E.space) :
    f.app (E.atCoset x) v = F.action.act x F.basepoint
      (f.app E.basepoint (E.action.act x⁻¹ (E.atCoset x) v)) := by
  rw [← f.transport]
  have h := E.action.cancel_inv x E.basepoint v
  rw [E.base_transport] at h
  rw [h]

theorem chart_formula (y : E.point) (z : F.point) :
    (fun x ↦ f.inCharts y z (E.atCoset x)) =
      (fun x ↦ F.atlas.forward z x ∘ₗ (f.app E.basepoint ∘ₗ E.atlas.backward y x)) := by
  funext x
  apply LinearMap.ext
  intro v
  simp only [inCharts,f.target_coset,comp_apply,f.lift_formula]
  rfl

/-- A fibrewise linear equivariant map is automatically algebraic.
The regularity statement uses the coordinates of the orbit itself. -/
theorem regular (q : OrbitFamily U r C) (y : E.point) (z : F.point) (t : E.point)
    (hy : (E.atlas.cut y).val t ≠ 0) (hz : (F.atlas.cut z).val (f.target t) ≠ 0) :
    RegFamily (C E.base) (f.inCharts y z) t := by
  obtain ⟨x,rfl⟩ := E.coset_onto t
  rw [f.target_coset] at hz
  apply (coset_family (q E.base) _ x).mpr
  change RegFamily (symbols r) (fun x ↦ f.inCharts y z (E.atCoset x)) x
  rw [f.chart_formula]
  exact (F.atlas.forward_regular z x hz).comp
    ((RegFamily.const _ _ _).comp (E.atlas.backward_regular (q E.base) y x hy))

end Hom
end Bundle

end BMSZ.Homogeneous
