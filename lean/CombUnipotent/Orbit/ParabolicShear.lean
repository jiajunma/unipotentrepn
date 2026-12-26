import CombUnipotent.Orbit.FixedComplement
import CombUnipotent.Orbit.IndexTransport

/-! # Real unipotent changes of Witt coordinates in Appendix A -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Analysis

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A factorization through a linear map, respecting either real or
quaternionic structures. -/
theorem Intertwines.factor {I : W →ₗ⋆[ℂ] W} {J : V →ₗ⋆[ℂ] V} {K : U →ₗ⋆[ℂ] U}
    {q : Bool} {f : W →ₗ[ℂ] V} {g : W →ₗ[ℂ] U} (hf : Intertwines I J f)
    (hg : Intertwines I K g) (hj : JSquare q J) (hk : JSquare q K)
    (h : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ B : V →ₗ[ℂ] U, Intertwines J K B ∧ ∀ w, B (f w) = g w := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr (fun y ↦ by obtain ⟨x,hx⟩ := y.prop; exact ⟨x,Subtype.ext hx⟩))
  obtain ⟨b,hb⟩ := (g.comp s).exists_extend
  have hb' (w) : b (f w) = g w := by
    change (b ∘ₗ (LinearMap.range f).subtype) (f.rangeRestrict w) = _
    rw [hb,comp_apply,← sub_eq_zero,← map_sub]
    refine mem_ker.mp (h ?_)
    rw [mem_ker,map_sub,sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict w))
  refine ⟨(2 : ℂ)⁻¹ • doubleReal q J K b,fun x ↦ ?_,fun w ↦ ?_⟩
  · rw [LinearMap.smul_apply,map_smulₛₗ,map_inv₀,map_ofNat,doubleReal_comm hj hk,
      LinearMap.smul_apply]
  · rw [LinearMap.smul_apply,doubleReal_apply,hb',hf,hb',← hg,hk,smul_smul,jsign_sq,one_smul,
      ← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

namespace Parabolic
variable {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ} {H : ClassicalSpace (U × V × W)}
  {N : Module.End ℂ V} {A B A' : V →ₗ[ℂ] U} {T : W →ₗ[ℂ] U}

/-- The relation retains the subspace used in the relative index. -/
def Over (H : ClassicalSpace (U × V × W)) (X Y : Module.End ℂ (U × V × W)) :=
  ∃ e, Conjugate H H X Y e ∧ (axis U V W).map e.toLinearMap = axis U V W

theorem Over.trans {X Y Z : Module.End ℂ (U × V × W)} (h : Over H X Y) (k : Over H Y Z) :
    Over H X Z := by
  obtain ⟨e,he,ha⟩ := h
  obtain ⟨f,hf,hb⟩ := k
  refine ⟨e.trans f,⟨he.toPreserves.trans hf.toPreserves,fun x ↦ ?_⟩,?_⟩
  · rw [LinearEquiv.trans_apply,hf.act,he.act,LinearEquiv.trans_apply]
  · rw [LinearEquiv.coe_trans,Submodule.map_comp,ha,hb]

theorem Over.index {X Y : Module.End ℂ (U × V × W)} (h : Over H X Y) :
    orbitIndex H Y (axis U V W) = orbitIndex H X (axis U V W) := by
  obtain ⟨_,he,ha⟩ := h
  simpa only [ha] using he.index (axis U V W)

variable [FiniteDimensional ℂ V]

/-- The exponential of the strictly upper block with entries B and R=-B*. -/
def shear (B : V →ₗ[ℂ] U) (R : W →ₗ[ℂ] V) : Module.End ℂ (U × V × W) where
  toFun x := (x.1 + B x.2.1 + (2 : ℂ)⁻¹ • B (R x.2.2), x.2.1 + R x.2.2, x.2.2)
  map_add' := by intros; simp [smul_add]; constructor <;> abel
  map_smul' := by intros; simp [smul_add,smul_comm (2 : ℂ)⁻¹]

namespace WittData

variable (Z : WittData C D H)
include Z

theorem shear_form (B : V →ₗ[ℂ] U) (x y : U × V × W) :
    H.B (shear B (offDiagonal C D B) x) (shear B (offDiagonal C D B) y) = H.B x y := by
  let R := offDiagonal C D B
  have hr (v w) : C.B v (R w) = -D (B v) w := offDiagonal_spec C D B v w
  have ht (w v) : C.B (R w) v = -(C.ε * D (B v) w) := by rw [C.B_swap,hr,mul_neg]
  rw [Z.form,Z.form]
  change witt C D (x.1 + B x.2.1 + (2 : ℂ)⁻¹ • B (R x.2.2), x.2.1 + R x.2.2, x.2.2)
    (y.1 + B y.2.1 + (2 : ℂ)⁻¹ • B (R y.2.2), y.2.1 + R y.2.2, y.2.2) = _
  simp only [witt,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  linear_combination hr x.2.1 y.2.2 + ht x.2.2 y.2.1 + (1/2 : ℂ) * hr (R x.2.2) y.2.2 +
    (1/2 : ℂ) * ht x.2.2 (R y.2.2)

theorem shear_real (hb : Intertwines C.J Z.left B) (x : U × V × W) :
    H.J (shear B (offDiagonal C D B) x) = shear B (offDiagonal C D B) (H.J x) := by
  simp [shear,Z.action,map_smulₛₗ]
  rw [hb,hb,Z.off_real hb,map_ofNat]
  exact ⟨rfl,rfl⟩

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

theorem shear_over (hn : N ∈ C.g) (hb : Intertwines C.J Z.left B)
    (ha : ∀ v, A' v = A v + B (N v)) (T : W →ₗ[ℂ] U) :
    Over H (assemble C D N A T).block
      (assemble C D N A' (T + B ∘ₗ offDiagonal C D A - A' ∘ₗ offDiagonal C D B)).block := by
  let R := offDiagonal C D B
  have hs (w) : offDiagonal C D A' w = offDiagonal C D A w - N (R w) := by
    apply sub_eq_zero.mp
    apply C.nondegenerate.2
    intro x
    rw [map_sub,map_sub,offDiagonal_spec,offDiagonal_spec,ha,map_add,LinearMap.add_apply]
    have he : C.B (N x) (R w) = -D (B (N x)) w := offDiagonal_spec C D B _ _
    linear_combination hn x (R w) - he
  let F := shear B R
  have hi : Function.Injective F := ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx ↦
    H.nondegenerate.1 x (fun y ↦ by
      rw [← Z.shear_form B]
      change H.B (F x) (F y) = 0
      rw [mem_ker.mp hx,map_zero,LinearMap.zero_apply])
  let e := LinearEquiv.ofBijective F ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  refine ⟨e,⟨⟨rfl,rfl,Z.shear_form B,Z.shear_real hb⟩,?_⟩,?_⟩
  · intro x
    change (assemble C D N A' (T + B ∘ₗ offDiagonal C D A - A' ∘ₗ R)).block (shear B R x) =
      shear B R ((assemble C D N A T).block x)
    simp only [assemble,block_apply,shear,coe_mk,AddHom.coe_mk,map_add,LinearMap.sub_apply,
      LinearMap.add_apply,comp_apply,hs,map_zero,smul_zero,Prod.mk.injEq,and_true]
    rw [ha x.2.1]
    constructor <;> abel
  · have hfix (x) (hx : x ∈ axis U V W) : e x = x := by
      change shear B R x = _
      apply Prod.ext <;> simp [shear,mem_axis.mp hx]
    ext x
    exact ⟨fun ⟨y,hy,h⟩ ↦ (h.symm.trans (hfix y hy)) ▸ hy,fun hx ↦ ⟨x,hx,hfix x hx⟩⟩

end WittData
end Parabolic
end BMSZ.Orbit
