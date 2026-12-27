import CombUnipotent.Analysis.SphericalRootsAdjoint

/-! # The compact centralizer preserves the radial tangent space -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Directions
open RootDensity Real Polar Polar.Tangent Matrix

variable {R : Signature} {m : ℕ}
  {H B : Type*} [Group H] [TopologicalSpace H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {T : Frame R m K B}
  {a : Coord R.rank → H} (D : Directions T a)

theorem compact_conj (k : K) (v : Angular R m) :
    D.hom k *ᵥ right R m v ∈ compact R m := by
  let q := fun x ↦ k * D.arc.f x * k⁻¹
  have hq : q 0 = 1 := by simp [q,D.arc.zero]
  have hp := D.arc.smooth.differentiable one_ne_zero 0
  have hu : DifferentiableAt ℝ (T.rep ∘ q) 0 := by
    simpa only [Function.comp_def,map_mul,q] using
      (hp.const_mul (T.rep k)).mul_const (T.rep k⁻¹)
  have hv : DifferentiableAt ℝ (fun z ↦ T.rep (q z)⁻¹) 0 := by
    simpa only [q,_root_.mul_inv_rev,inv_inv,map_mul,mul_assoc] using
      ((D.arc.inv 0).const_mul (T.rep k)).mul_const (T.rep k⁻¹)
  have h := tangent_mem ((compact R m).map T.Φ) hu hv (by simp [hq]) (by simp [hq])
    (fun z ↦ by rw [Function.comp_apply,← map_mul,mul_inv_cancel,map_one])
    (fun z ↦ T.skew (q z)) v
  have he : T.rep ∘ q = fun z ↦ T.rep k * (T.rep ∘ D.arc.f) z * T.rep k⁻¹ := by
    simp only [q,Function.comp_def,map_mul]
  rw [he,fderiv_mul_const' (hp.const_mul _),fderiv_const_mul hp] at h
  have hh : T.ρ k * fderiv ℝ (T.rep ∘ D.arc.f) 0 v * T.ρ (k:H)⁻¹ ∈
      (compact R m).map T.Φ := h
  rw [D.arc.deriv,← D.conjugate] at hh
  simpa only [T.read_apply] using (T.read_mem hh).1

theorem inner (ho : Orthogonal T) (k : K) (v w : Space R m) :
    (D.hom k *ᵥ v) ⬝ᵥ (D.hom k *ᵥ w) = v ⬝ᵥ w := by
  have he : (D.hom k)ᵀ * D.hom k = 1 := ho k⁻¹
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,he,one_mulVec]

theorem pure_radial (ho : Orthogonal T) (k : K) (t : Coord R.rank) (i : Fin m) :
    (D.hom k *ᵥ Polar.Tangent.axis R m t) (.inl (.inr i)) = 0 := by
  let v : Angular R m := Pi.single (.inr i) 1
  have he : right R m v = Pi.single (.inl (.inr i)) 1 := by
    ext j
    rcases j with (((j|j)|j)|j) <;> simp [right,v,Pi.single_apply]
  let y := D.hom (k⁻¹ : K) *ᵥ right R m v
  have hh : D.hom k *ᵥ y = Pi.single (.inl (.inr i)) 1 := by
    rw [show y = _ from rfl,mulVec_mulVec,← map_mul,Subgroup.coe_inv,mul_inv_cancel,
      map_one,one_mulVec,he]
  have h := D.inner ho k (Polar.Tangent.axis R m t) y
  rw [hh,dotProduct_single,mul_one] at h
  rw [h]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases j with j|j
  · change 0 * _ = 0
    rw [zero_mul]
  · exact mul_eq_zero_of_right _ ((D.compact_conj k⁻¹ v).2 j)

theorem fixed (k : K) (hc : Commute (a (height R)) (k : H)) (t : Coord R.rank) :
    D.hom (a (height R)) *ᵥ (D.hom k *ᵥ Polar.Tangent.axis R m t) =
      D.hom k *ᵥ Polar.Tangent.axis R m t := by
  have he : D.hom (a (height R)) *ᵥ Polar.Tangent.axis R m t = Polar.Tangent.axis R m t := by
    rw [D.hom_axis]
    ext i
    rw [mulVec_diagonal]
    rcases i with i|i <;> simp [Polar.Tangent.axis,weights]
  rw [mulVec_mulVec,← map_mul,hc.eq,map_mul,← mulVec_mulVec,he]

theorem axis_vector (ho : Orthogonal T) (k : K) (hc : Commute (a (height R)) (k : H))
    (t : Coord R.rank) :
    ∃ s, D.hom k *ᵥ Polar.Tangent.axis R m t = Polar.Tangent.axis R m s := by
  let v := D.hom k *ᵥ Polar.Tangent.axis R m t
  have hh (i : Axes R m) (hi : weights (height R) i ≠ 0) : v i = 0 := by
    have he := congrFun (D.fixed k hc t) i
    rw [D.hom_axis,mulVec_diagonal] at he
    have hn : exp (weights (height R) i) ≠ 1 := fun e ↦ hi (exp_injective (e.trans exp_zero.symm))
    by_contra h
    exact hn ((mul_eq_right₀ h).mp he)
  refine ⟨fun i ↦ v (.inr i),?_⟩
  ext i
  rcases i with (((i|i)|i)|i)
  · exact hh (.inl (.inl (.inl i))) (neg_ne_zero.mpr (positive_root R i).ne')
  · exact hh (.inl (.inl (.inr i))) (positive_root R i).ne'
  · exact D.pure_radial ho k t i
  · rfl

end BMSZ.Analysis.Positive.ClassicalRoots.Directions
