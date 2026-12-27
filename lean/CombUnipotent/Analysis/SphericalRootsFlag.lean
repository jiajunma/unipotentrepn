import CombUnipotent.Analysis.SphericalRootsModel

/-! # Unit principal minors on the opposite cell by contraction to K -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Matrix MeasureTheory Filter Topology

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}
  {C : Triangular.Chart B (w o)}

namespace Model
variable (M : Model C K z)

theorem opposite_limit {x : G} {k : K}
    (h : Tendsto (fun s ↦ ray C s * x * (ray C s)⁻¹) atTop (𝓝 (k : G))) :
    Preserves (M.rep k) := by
  intro i j
  have h₁ := (((eval_cont (.inr i) (.inl j)).comp M.cont).tendsto _).comp h
  have h₂ := (decay (o := o) i j).mul_const (M.rep x (.inr i) (.inl j))
  rw [zero_mul] at h₂
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ (Eventually.of_forall fun s ↦ M.component s x i j)

theorem opposite_det {x : G} {k : K}
    (h : Tendsto (fun s ↦ ray C s * x * (ray C s)⁻¹) atTop (𝓝 (k : G))) :
    |(principal (M.rep x)).det| = 1 := by
  have hc := (((principal_cont.comp M.cont).matrix_det).tendsto _).comp h
  have he : (principal (M.rep x)).det = (principal (M.rep k)).det :=
    tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hc
      (Eventually.of_forall fun s ↦ (M.determinant_rev _ _).symm)
  rw [he]
  exact compact_det (M.compact k) (M.opposite_limit h)

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace B]

theorem flag_of_tendsto {x : G} {k : K}
    (h : Tendsto (fun s ↦ ray C s * x * (ray C s)⁻¹) atTop (𝓝 (k : G))) :
    M.adjoint.flag x := by
  have h' : Tendsto (fun s ↦ ray C s * x⁻¹ * (ray C s)⁻¹) atTop (𝓝 (↑k⁻¹ : G)) := by
    simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc,Subgroup.coe_inv] using h.inv
  change |((frame n z)ᵀ * (M.rep x⁻¹ * frame n z)).det| = 1
  rw [principal_eq]
  exact M.opposite_det h'

theorem flag_stable (t : Coord R.rank) (x : G) (h : M.adjoint.flag x) :
    M.adjoint.flag (axis C t * x * (axis C t)⁻¹) := by
  change |((frame n z)ᵀ * (M.rep x⁻¹ * frame n z)).det| = 1 at h
  change |((frame n z)ᵀ * (M.rep (axis C t*x*(axis C t)⁻¹)⁻¹ * frame n z)).det| = 1
  rwa [principal_eq,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,M.determinant_rev,← principal_eq]

end Model
end BMSZ.Analysis.Positive.ClassicalRoots
