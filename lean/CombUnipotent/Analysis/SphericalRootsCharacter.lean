import CombUnipotent.Analysis.SphericalRoots

/-! # Continuous real characters in the split coordinates -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory MeasureTheory.Measure Filter Topology

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {B K M L : Subgroup G} (C : Triangular.Chart B (ClassicalRoots.w o))

omit [IsTopologicalGroup G] in
theorem axis_add (t u : Coord R.rank) : C.axis (t+u) = C.axis t * C.axis u := by
  have h := contract o C (C.axis t * C.axis u)
  have he (a) : (C.axis a)⁻¹ * (C.axis t * C.axis u) * C.axis a = C.axis t * C.axis u := by
    rw [mul_assoc,mul_assoc,C.axis_comm u a,← mul_assoc (C.axis t),C.axis_comm t a,
      ← mul_assoc,inv_mul_cancel_left]
  simp only [he,C.H_mul,C.H_axis] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

omit [IsTopologicalGroup G] [T2Space G] in
theorem axis_cont : Continuous (axis C) :=
  continuous_subtypeVal.comp (C.split.continuous.comp (continuous_id'.prodMk continuous_const))

variable (χ : G → ℝ) (hm : ∀ x y, χ (x*y) = χ x + χ y)

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] in
include hm in
theorem conj (x y : G) : χ (x⁻¹ * y * x) = χ y := by
  have h : χ x⁻¹ + χ x = 0 := by
    rw [← hm,inv_mul_cancel]
    have he := hm 1 1
    rw [one_mul] at he
    linarith
  rw [hm,hm]
  linarith

omit [IsTopologicalGroup G] [T2Space G] in
include hm in
theorem compact_trivial [CompactSpace K] (hc : Continuous χ) (k : K) : χ k = 0 := by
  have h : Continuous (fun m : K ↦ χ m) := hc.comp continuous_subtypeVal
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty h.continuousOn
  obtain ⟨l,_,hl⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty h.continuousOn
  have ha : χ ((u*k : K) : G) ≤ χ u := hu (Set.mem_univ _)
  have hb : χ l ≤ χ ((l*k : K) : G) := hl (Set.mem_univ _)
  rw [Subgroup.coe_mul,hm] at ha hb
  linarith

def restriction (hc : Continuous χ) (hm : ∀ x y, χ (x*y) = χ x + χ y) :
    Coord R.rank →L[ℝ] ℝ :=
  AddMonoidHom.toRealLinearMap (AddMonoidHom.mk' (fun t ↦ χ (axis C t))
    (fun t u ↦ by rw [axis,axis_add,Subgroup.coe_mul,hm]; rfl)) (hc.comp (axis_cont C))

omit [IsTopologicalGroup G] in
include hm in
theorem read_character [CompactSpace K] (D : ANCoordinates B K) (hc : Continuous χ) (g : G) :
    χ g = restriction C χ hc hm (C.H (D.β g)) := by
  have ha := ((hc.comp continuous_subtypeVal).tendsto _).comp (contract o C (D.β g))
  simp only [Function.comp_apply,Function.comp_def,Subgroup.coe_mul,Subgroup.coe_inv,conj χ hm] at ha
  calc
    _ = χ (D.β g) := by
      conv_lhs => rw [← D.reconstruct g]
      rw [hm,compact_trivial χ hm hc (D.κ g),add_zero]
    _ = _ := tendsto_nhds_unique tendsto_const_nhds ha

variable {C} {χ}

omit [IsTopologicalGroup G] in
theorem Factor.reflect_fixed (F : Factor C K) (hc : Continuous χ)
    (hm : ∀ x y, χ (x*y) = χ x + χ y) :
    F.root.α (dual (restriction C χ hc hm)) = 0 := by
  let ξ := restriction C χ hc hm
  have h (t : Coord R.rank) : ξ t = ξ (F.root.reflect t) := by
    have he := congrArg χ (F.reflect t)
    rw [hm,hm,add_comm] at he
    exact add_left_cancel he
  have ha := h F.root.v
  rw [Simple.reflect,F.root.coroot,map_sub,map_smul,smul_eq_mul] at ha
  have hv : ξ F.root.v = 0 := by linarith
  change F.root.α (dual ξ) = 0
  by_contra hn
  rcases lt_or_gt_of_ne hn with hn|hn
  · have hu : 0 < F.root.α (dual (-ξ)) := by
      rw [show dual (-ξ) = -dual ξ by rfl,map_neg]
      exact neg_pos.mpr hn
    simpa [hv] using (F.root.dual_pos (-ξ)).mp hu
  · exact (F.root.dual_pos ξ).mp hn |>.ne' <| hv

omit [IsTopologicalGroup G] [T2Space G] in
theorem Factor.commute (F : Factor C K) {t : Coord R.rank} (ht : F.root.α t = 0)
    (x : Shell.Space F.root.m F.root.n) :
    Commute (axis C t) ((F.w : G) * F.u x) := by
  have he := F.reflect t
  rw [Simple.reflect,ht,zero_smul,sub_zero] at he
  have hs := F.scale t x
  rw [ht,show Shell.shrink 0 x = x by ext <;> simp [Shell.shrink,dilate],mul_assoc,inv_mul_eq_iff_eq_mul] at hs
  exact Commute.mul_right he (show Commute (axis C t) (F.u x : G) from congrArg Subtype.val hs.symm)

end BMSZ.Analysis.Positive.ClassicalRoots
