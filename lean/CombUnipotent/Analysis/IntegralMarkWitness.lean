import CombUnipotent.Orbit.DoubleLevel
import CombUnipotent.Analysis.IntegralMarkProbe

/-! # An anisotropic generator for every nonempty graded orthogonal row -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}


variable {m : ℕ} {b : ℂ}

omit [FiniteDimensional ℂ V] in
theorem grade_pow (he : e ∈ C.p) (n : ℕ) (x : V) :
    C.S ((e^n) x) = (-1 : ℂ)^n • (e^n) (C.S x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,he.2,ih,map_smul,pow_succ',
      mul_smul,neg_one_smul]

omit [FiniteDimensional ℂ V] in
theorem grade_project (C : ClassicalSpace V) {c : ℂ} (hc : c*c = 1) (x : V) :
    C.S (x + c • C.S x) = c • (x + c • C.S x) := by
  rw [map_add,map_smul,C.S_sq,smul_add,smul_smul,hc,one_smul,add_comm]

omit [FiniteDimensional ℂ V] in
theorem grade_lower (he : e ∈ C.p) {n : ℕ} {x : V} (hx : (e^n) x = 0) :
    (e^n) (C.S x) = 0 := by
  have h := grade_pow he n x
  rw [hx,map_zero,eq_comm,smul_eq_zero] at h
  exact h.resolve_left (by simp)

omit [FiniteDimensional ℂ V] in
theorem neg_one_square (n : ℕ) : (-1:ℂ)^n * (-1:ℂ)^n = 1 := by
  rw [← mul_pow]; simp

omit [FiniteDimensional ℂ V] in
theorem exists_anisotropic (B : LinearMap.BilinForm ℂ V)
    (A : Submodule ℂ V) (hs : ∀ x y, B x y = B y x)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hne : B x y ≠ 0) :
    ∃ v ∈ A, B v v ≠ 0 := by
  by_contra! hn
  apply hne
  have h := hn _ (A.add_mem hx hy)
  rw [BilinForm.add_left,BilinForm.add_right,BilinForm.add_right,hn _ hx,hn _ hy,
    zero_add,add_zero,hs y x,← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem primitive_witness (hd : C.d = (-1:ℂ)^m) (hε : C.ε = (-1:ℂ)^m)
    (he : e ∈ C.p) (hb : b*b = 1) (hn : 0 < finrank ℂ (C.kernelEndPiece e m b)) :
    ∃ v : V, (e^(m+1)) v = 0 ∧ C.S v = ((-1:ℂ)^m * b) • v ∧ C.B v ((e^m) v) ≠ 0 := by
  let U := C.kernelEnd e m b
  let A := (C.kernelEnd e (m+1) b).comap U.subtype
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp hn
  obtain ⟨u,rfl⟩ := A.mkQ_surjective x
  have hu : u.val ∉ C.kernelEnd e (m+1) b := fun h ↦ hx ((Submodule.Quotient.mk_eq_zero A).mpr h)
  obtain ⟨h0,hs,v,hv⟩ := (C.mem_kernelEnd e m b _).mp u.prop
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ ker (e^(m+1)), C.B w u.val ≠ 0 := by
    by_contra! h
    apply hu
    rw [C.mem_kernelEnd]
    have ht : u.val ∈ range (e^(m+1)) := by
      rw [← orthogonal_ker_pow he.1]
      exact h
    exact ⟨h0,hs,ht⟩
  let c := (-1:ℂ)^m * b
  have hc : c*c=1 := by unfold c; rw [mul_mul_mul_comm,neg_one_square,hb,one_mul]
  let T := ker (e^(m+1)) ⊓ C.S.eigenspace c
  have ht (x : V) (h : (e^(m+1)) x = 0) : x + c • C.S x ∈ T :=
    ⟨mem_ker.mpr (by rw [map_add,map_smul,h,grade_lower he h,smul_zero,add_zero]),
      Module.End.mem_eigenspace_iff.mpr (grade_project C hc x)⟩
  have hv' : (e^(m+1)) v = 0 := by rw [pow_succ',mul_apply_eq_comp,hv,h0]
  have hm : (e ^ m) (C.S v) = c • u.val := by
    rw [show c = (-1:ℂ)^m * b from rfl,mul_smul,← hs,← hv,grade_pow he,smul_smul,
      neg_one_square,one_smul]
  let B : LinearMap.BilinForm ℂ V := C.B.compl₂ (e^m)
  have hs' (x y : V) : B x y = B y x := by
    change C.B x ((e^m) y) = C.B y ((e^m) x)
    rw [C.B_swap _ y,skew_pow he.1,hε,← mul_assoc,neg_one_square,one_mul]
  have hn' : B (w + c • C.S w) (v + c • C.S v) ≠ 0 := by
    change C.B _ ((e^m) _) ≠ 0
    rw [map_add (e^m),map_smul (e^m),hv,hm,smul_smul,hc,one_smul,← two_smul ℂ,
      BilinForm.smul_right,BilinForm.add_left,BilinForm.smul_left,C.S_move,hs,
      BilinForm.smul_right,hd,← mul_assoc _ b,← mul_assoc,
      show c * ((-1)^m * b) = 1 from hc,one_mul,← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hw')
  obtain ⟨y,hy,hne⟩ := exists_anisotropic B T hs' (ht w (mem_ker.mp hw)) (ht v hv') hn'
  exact ⟨y,mem_ker.mp hy.1,Module.End.mem_eigenspace_iff.mp hy.2,hne⟩

end BMSZ.ClassicalSpace.PolarOrbit
