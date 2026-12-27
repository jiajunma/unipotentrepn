import CombUnipotent.Analysis.IntegralMarkOrbitExistence

/-! # The primitive bilinear forms on the graded Jordan heads -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

variable (hx : x ∈ C.p) (u : GradedHead C x n U)

include hx u in
theorem head_nondegenerate {z : V} (hz : z ∈ U) (hf : ∀ v ∈ U, C.B v ((x^n) z) = 0) :
    z = 0 := by
  apply Submodule.disjoint_def.mp u.disjoint z _ hz
  refine ⟨?_,?_⟩
  · change x ((x^n) z) = 0
    rw [← mul_apply_eq_comp,← pow_succ']
    exact mem_ker.mp (u.le hz)
  rw [← orthogonal_ker_pow hx.1]
  intro v hv
  rw [← u.cover] at hv
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨w,hw⟩ := ha.2
  rw [BilinForm.add_left,hf _ hb,add_zero,C.B_swap,skew_pow hx.1,← hw,
    C.B_swap ((x^(n+1)) w),skew_pow hx.1,mem_ker.mp (u.le hz),map_zero]
  simp

include hx u in
theorem grade_nondegenerate (ha : a*a = 1) {b : ℂ} (hb : C.d * a = topGrade n b)
    (z : Grade C U (topGrade n a))
    (hf : ∀ v : Grade C U (topGrade n b), C.B v.val ((x^n) z.val) = 0) :
    z = 0 := by
  apply Subtype.ext
  apply head_nondegenerate hx u z.prop.1
  intro v hv
  have he : topGrade n b * topGrade n b = 1 := by
    rw [← hb,mul_mul_mul_comm,C.d_sq,ha,one_mul]
  have hs := Module.End.mem_eigenspace_iff.mp (pow_bottom hx u z).1.2
  have h := hf ⟨v + topGrade n b • C.S v,
    U.add_mem hv (U.smul_mem _ (u.stable _ hv)),
    Module.End.mem_eigenspace_iff.mpr (grade_project C he v)⟩
  change C.B (v + topGrade n b • C.S v) ((x^n) z.val) = 0 at h
  rw [BilinForm.add_left,BilinForm.smul_left,C.S_move,hs,BilinForm.smul_right,
    ← mul_assoc C.d,hb,← mul_assoc,he,one_mul,← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

include hx u in
theorem grade_le (ha : a*a = 1) {b : ℂ} (hb : b*b = 1) (h : C.d * (-1)^n * a = b) :
    finrank ℂ (C.kernelEndPiece x n a) ≤ finrank ℂ (C.kernelEndPiece x n b) := by
  let A := U ⊓ C.S.eigenspace (topGrade n a)
  let B := U ⊓ C.S.eigenspace (topGrade n b)
  let R := (C.B.compl₂ (x^n)).flip.compl₁₂
    (Submodule.subtype A) (Submodule.subtype B)
  have hb' : C.d * a = topGrade n b := by
    rw [← h,topGrade,← mul_assoc,← mul_assoc,mul_comm _ C.d,mul_assoc C.d,neg_one_square,mul_one]
  have hi : Function.Injective R := (injective_iff_map_eq_zero _).mpr fun z hz ↦
    grade_nondegenerate hx u ha hb' z (fun v ↦ LinearMap.congr_fun hz v)
  rw [← (u.equiv hx ha).finrank_eq,← (u.equiv hx hb).finrank_eq]
  have hh := LinearMap.finrank_le_finrank_of_injective hi
  simpa [B,A,Grade] using hh

end BMSZ.ClassicalSpace.PolarOrbit.Graded
