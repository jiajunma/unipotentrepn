import CombUnipotent.Analysis.IntegralMarkShift

/-! # A determinant filtration for the positive grading character -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}


omit [FiniteDimensional ℂ V] in
theorem range_grade (he : e ∈ C.p) (n : ℕ) {x : V} (hx : x ∈ range (e ^ n)) :
    C.S x ∈ range (e ^ n) := by
  induction n generalizing x with
  | zero => exact ⟨C.S x, by simp⟩
  | succ n ih =>
    rw [pow_succ'] at hx ⊢
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,hv⟩ := ih (show (e^n) u ∈ range (e^n) from ⟨u,rfl⟩)
    exact ⟨-v,by rw [mul_apply_eq_comp,mul_apply_eq_comp,map_neg,hv,map_neg,he.2]⟩

omit [FiniteDimensional ℂ V] in
theorem layer_step (he : e ∈ C.p) (n : ℕ) (a : ℂ) :
    ∀ x ∈ layer C e n a, e x ∈ layer C e (n+1) (-a) := by
  rintro x ⟨hx,v,rfl⟩
  exact ⟨Module.End.mem_eigenspace_iff.mpr (by
    rw [he.2,Module.End.mem_eigenspace_iff.mp hx,map_smul,neg_smul]),
    v,by rw [pow_succ',mul_apply_eq_comp]⟩

omit [FiniteDimensional ℂ V] in
theorem layer_preimage (he : e ∈ C.p) (n : ℕ) {a : ℂ} (ha : a*a = 1)
    {x : V} (hx : x ∈ layer C e (n+1) (-a)) :
    ∃ y ∈ layer C e n a, e y = x := by
  obtain ⟨hx,u,rfl⟩ := hx
  rw [pow_succ',mul_apply_eq_comp] at hx ⊢
  let v := (e ^ n) u
  have hv : v ∈ range (e ^ n) := ⟨u,rfl⟩
  have hw : e (C.S v) = a • e v := by
    have hh : C.S (e v) = -a • e v := Module.End.mem_eigenspace_iff.mp hx
    rwa [he.2,neg_smul,neg_inj] at hh
  refine ⟨(2⁻¹ : ℂ) • (v + a • C.S v),⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩,?_⟩
  · rw [map_smul,map_add,map_smul,C.S_sq,smul_comm a (2⁻¹ : ℂ),smul_add a,
      smul_smul,ha,one_smul,add_comm]
  · exact Submodule.smul_mem _ _ (Submodule.add_mem _ hv
      (Submodule.smul_mem _ _ (range_grade he n hv)))
  · rw [map_smul,map_add,map_smul,hw,smul_smul,ha,one_smul,← two_smul ℂ,inv_smul_smul₀]
    norm_num

theorem Central.sheet_step (q : Central C e g) (he : e ∈ C.p) (n : ℕ)
    {a : ℂ} (ha : a*a = 1) :
    sheet C e g n a = band C e g n a * sheet C e g (n+1) (-a) := by
  let π := e.restrict (p := layer C e n a) (q := layer C e (n+1) (-a)) (layer_step he n a)
  rw [sheet,band,sheet,(q.stable_layer (n+1) (-a)).det]
  refine detOn_exact (q.stable_layer n a) (q.stable_end n a)
    (fun _ h ↦ ⟨h.1.2,h.2⟩) π ?_ ?_ _ (fun x ↦ Subtype.ext (q.commute x.val))
  · intro x
    obtain ⟨v,hv,h⟩ := layer_preimage he n ha x.prop
    exact ⟨⟨v,hv⟩,Subtype.ext h⟩
  · intro x
    constructor
    · intro hx
      exact ⟨⟨mem_ker.mpr (congrArg Subtype.val hx),x.prop.1⟩,x.prop.2⟩
    · intro hx
      exact Subtype.ext (mem_ker.mp hx.1.1)

theorem trivial_sheet (C : ClassicalSpace V) (g : V ≃ₗ[ℂ] V) {n : ℕ}
    (hn : e ^ n = 0) (a : ℂ) : sheet C e g n a = 1 := by
  apply detOn_id
  rintro x ⟨_,v,rfl⟩
  rw [hn,LinearMap.zero_apply,map_zero]

theorem trivial_band (C : ClassicalSpace V) (g : V ≃ₗ[ℂ] V) {n : ℕ}
    (hn : e ^ n = 0) (a : ℂ) : band C e g n a = 1 := by
  apply detOn_id
  rintro x ⟨_,v,rfl⟩
  rw [hn,LinearMap.zero_apply,map_zero]

end BMSZ.ClassicalSpace.PolarOrbit
