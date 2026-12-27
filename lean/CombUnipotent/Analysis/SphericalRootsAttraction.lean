import CombUnipotent.Analysis.SphericalRootsMinor

/-! # Convergence of the normalized positive frame in the open chart -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Model
open MeasureTheory Matrix VolumeFrame RootDensity Real Filter Topology

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}
  {C : Triangular.Chart B (w o)} (A : Model C K z)

def normal (x : G) := A.rep x⁻¹ * frame n z * (principal (A.rep x⁻¹))⁻¹

def shrink {o : Order R n} (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ exp (-w o (s • height R) i)

def flow (x : G) (s : ℝ) :=
  A.rep (ray C s) * A.normal x * shrink (o := o) s

theorem normal_top {x : G} (hx : A.test x ≠ 0) : (frame n z)ᵀ * A.normal x = 1 := by
  rw [normal,← Matrix.mul_assoc,principal_eq]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx)

theorem flow_top {x : G} (hx : A.test x ≠ 0) (s : ℝ) :
    (frame n z)ᵀ * A.flow x s = 1 := by
  ext i j
  have h := A.normal_top hx
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) h
  change ((frame n z)ᵀ * A.normal x) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j at he
  rw [frame_left] at he
  rw [frame_left,flow,ray,axis,A.diagonal,shrink,Matrix.mul_diagonal,Matrix.diagonal_mul,he,ambient]
  by_cases e : i = j
  · subst j
    rw [Matrix.one_apply_eq,mul_one,← exp_add,add_neg_cancel,exp_zero]
  · simp [Matrix.one_apply_ne e]

theorem flow_limit (x : G) (i : Fin n ⊕ Fin z) (j : Fin n) :
    Tendsto (fun s ↦ A.flow x s (.inr i) j) atTop (𝓝 0) := by
  have he (s : ℝ) : A.flow x s (.inr i) j =
      exp (-(s * (ambient o z (height R) (.inl j) - ambient o z (height R) (.inr i)))) *
        A.normal x (.inr i) j := by
    rw [flow,ray,axis,A.diagonal,shrink,Matrix.mul_diagonal,Matrix.diagonal_mul,
      ambient_smul,w_smul,mul_right_comm,← exp_add]
    congr 2
    rw [ambient]
    ring
  simp only [he]
  simpa only [zero_mul] using (decay (o := o) i j).mul_const (A.normal x (.inr i) j)



def compactPart {C : Triangular.Chart B (w o)} (D : ANCoordinates B K) (x : G) (s : ℝ) : K :=
  (D.κ (x*(ray C s)⁻¹))⁻¹

theorem factor (D : ANCoordinates B K) (x : G) (s : ℝ) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ,
      A.flow x s = A.rep (compactPart (C := C) D x s) * frame n z * T := by
  let b := D.β (x*(ray C s)⁻¹)
  have he : ray C s * x⁻¹ = (compactPart (C := C) D x s : G) * ((b⁻¹ : B) : G) := by
    have h := congrArg Inv.inv (D.reconstruct (x*(ray C s)⁻¹))
    rw [_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv] at h
    exact h.symm
  refine ⟨principal (A.rep (b⁻¹ : B)) * (principal (A.rep x⁻¹))⁻¹ * shrink (o := o) s,?_⟩
  rw [flow,normal,← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,he,map_mul,
    Matrix.mul_assoc _ (A.rep (b⁻¹ : B)),(A.positive_block b⁻¹).stable]
  simp only [Matrix.mul_assoc]

theorem compact_frame (D : ANCoordinates B K) {x : G} (hx : A.test x ≠ 0) (s : ℝ) :
    A.rep (compactPart (C := C) D x s) * frame n z =
      A.flow x s * principal (A.rep (compactPart (C := C) D x s)) := by
  obtain ⟨T,he⟩ := A.factor D x s
  have h := A.flow_top hx s
  rw [he,← Matrix.mul_assoc,principal_eq,mul_eq_one_comm] at h
  rw [he,Matrix.mul_assoc,h,Matrix.mul_one]

theorem limit_preserves (D : ANCoordinates B K) {x : G} (hx : A.test x ≠ 0)
    {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) {k : K}
    (hk : Tendsto (fun i ↦ compactPart (C := C) D x (s i)) atTop (𝓝 k)) :
    Preserves (A.rep k) := by
  intro i j
  let f := fun a : ℕ ↦ A.rep (compactPart (C := C) D x (s a))
  have hf : Tendsto f atTop (𝓝 (A.rep k)) :=
    (A.cont.tendsto _).comp ((continuous_subtypeVal.tendsto _).comp hk)
  have hv := ((eval_cont (.inr i) (.inl j)).tendsto _).comp hf
  have he (a) : f a (.inr i) (.inl j) =
      ∑ u : Fin n, A.flow x (s a) (.inr i) u * f a (.inl u) (.inl j) := by
    rw [← frame_right (f a) (.inr i) j]
    unfold f
    rw [A.compact_frame D hx,Matrix.mul_apply]
    rfl
  have hh : Tendsto (fun a ↦ f a (.inr i) (.inl j)) atTop (𝓝 0) := by
    simp_rw [he]
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin n))) (M := ℝ)]
    apply tendsto_finsetSum
    intro u _
    simpa only [Function.comp_def,zero_mul] using
      ((A.flow_limit x i u).comp hs).mul (((eval_cont (.inl u) (.inl j)).tendsto _).comp hf)
  exact tendsto_nhds_unique hv hh

end BMSZ.Analysis.Positive.ClassicalRoots.Model
