import CombUnipotent.Analysis.CartanPatchLocal

/-! # Openness at a regular product of three matrix factors -/

noncomputable section
namespace BMSZ.Analysis.Polar.Factors

open Matrix Set RootDensity Topology

variable {G X B : Type*} [Group G] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {R : Signature} {m : ℕ}
    {S : Set (X × Coord R.rank)} {f : X × Coord R.rank → G}
    [NormedRing B] [NormedAlgebra ℝ B] (F : Factors R m S f B)

def restrict {T : Set (X × Coord R.rank)} (h : T ⊆ S) : Factors R m T f B where
  ρ := F.ρ
  U := F.U
  D := F.D
  V := F.V
  factor := F.factor
  differentiable x hx := F.differentiable x (h hx)
  Φ := F.Φ
  inj := F.inj
  b := F.b
  A := F.A
  Q := F.Q
  unitDet x hx := F.unitDet x (h hx)
  z := F.z
  left x hx := F.left x (h hx)
  radial x hx := F.radial x (h hx)
  right x hx := F.right x (h hx)
  shift x hx := F.shift x (h hx)
  rotate x hx := F.rotate x (h hx)

variable [TopologicalSpace G] [IsTopologicalGroup G]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ B]

theorem transverse (hc : Continuous F.ρ) (hi : Function.Injective F.ρ)
    (hd : ∀ g, ∃ w, F.Φ w = F.ρ g - F.ρ g⁻¹)
    {x : X × Coord R.rank} (hx : x ∈ S) (ha : (F.A x.1).det ≠ 0)
    (hr : x.2 ∉ walls R) (hf : ContinuousAt f x)
    (hs : ContDiffAt ℝ 1 (F.ρ ∘ f) x) :
    ∃ U ∈ 𝓝 x, InjOn f U ∧ ∀ V ⊆ U, IsOpen V → IsOpen (f '' V) := by
  have h := (hs.hasStrictFDerivAt (F.smooth x hx).hasFDerivAt one_ne_zero).const_mul
    (F.ρ (f x)⁻¹)
  have he : (fun u ↦ F.ρ (f x)⁻¹ * (F.ρ ∘ f) u) =
      (fun u ↦ F.ρ ((f x)⁻¹ * f u)) := by simp
  rw [he] at h
  refine local_chart F.ρ hc hi hf ?_ ?_ h
  · intro u v he
    change F.ρ (f x)⁻¹ * fderiv ℝ (F.ρ ∘ f) x u =
      F.ρ (f x)⁻¹ * fderiv ℝ (F.ρ ∘ f) x v at he
    have h' := congrArg (F.ρ (f x) * ·) he
    rw [← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,one_mul] at h'
    exact F.immersion x hx ha hr h'
  intro g
  let L := frame R m x.2 (F.A x.1) (F.Q x)
  have hu : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    apply abs_pos.mp
    unfold L
    rw [det_frame_of_abs R m _ _ (F.unitDet x hx)]
    exact mul_pos (abs_pos.mpr ha) (abs_pos.mpr (root_ne R hr))
  obtain ⟨w,hw⟩ := hd g
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu w
  obtain ⟨z,hz⟩ := F.b.equivFun.surjective u
  refine ⟨z,?_⟩
  change F.ρ (f x)⁻¹ * fderiv ℝ (F.ρ ∘ f) x z = _
  rw [F.logarithmic x hx,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,hz]
  exact (congrArg F.Φ hu).trans hw

end BMSZ.Analysis.Polar.Factors
