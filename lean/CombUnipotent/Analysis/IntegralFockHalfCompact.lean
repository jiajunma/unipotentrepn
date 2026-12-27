import CombUnipotent.Analysis.IntegralFockHalfTwo
import CombUnipotent.Analysis.CompactVacuumZeta

/-! # The half determinant on the compact subgroup -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
open Module Symplectic OrthogonalSum Heisenberg
open Complex (I I_ne_zero)

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} (hd : P.IsHoweDual Q)
  (g : P.realGroup) (k : Q.realGroup)
  (hg : g.val ∈ P.compactGroup) (hk : k.val ∈ Q.compactGroup)

theorem grade {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}
    (h : C.d = -1) (x : E) : C.S x = I⁻¹ • C.L x := by
  rw [C.L_eq_phase_S,ClassicalSpace.phase,h,ite_eq_right (by norm_num : (-1:ℂ) ≠ 1),
    inv_smul_smul₀ I_ne_zero]

omit [FiniteDimensional ℂ V] in
theorem on_creation {x} (hx : x ∈ P.creation Q) : block (pair hd g k) x = x := by
  have he : (P.howeSpace Q hd).S x = x := by
    rw [grade rfl]
    rw [P.mem_creation_iff_eigen] at hx
    exact (congrArg (I⁻¹ • ·) hx).trans (inv_smul_smul₀ I_ne_zero x)
  rw [block_apply,plus_fixed _ he,minus_kills _ he,map_zero,map_zero,add_zero]

omit [FiniteDimensional ℂ V] in
include hg hk in
theorem on_polarization {x} (hx : x ∈ P.polarization Q) :
    block (pair hd g k) x = (pair hd g k).val x := by
  have he : (P.howeSpace Q hd).S x = -x := by
    rw [grade rfl]
    rw [P.mem_polarization_iff_eigen] at hx
    exact (congrArg (I⁻¹ • ·) hx).trans (by rw [neg_smul,smul_neg,inv_smul_smul₀ I_ne_zero])
  have hc : (pair hd g k).val ∈ (P.howeSpace Q hd).compactGroup :=
    P.howeAction_mem_compactGroup Q hd hg hk
  rw [block_apply,plus_kills _ he,minus_fixed _ he,zero_add]
  exact minus_fixed _ (by rw [S_comm _ _ hc,he,map_neg])

theorem det_inverse :
    LinearMap.det (Two.Fock.inverse hd g k hg hk) * LinearMap.det (block (pair hd g k)) = 1 := by
  let T := block (pair hd g k)
  have h₁ : P.polarization Q ∈ Module.End.invtSubmodule T := by
    intro x hx
    rw [Submodule.mem_comap,show T x = _ from on_polarization hd g k hg hk hx]
    exact Two.Fock.inv_mem hd g⁻¹ k⁻¹ (P.compactGroup.inv_mem hg) (Q.compactGroup.inv_mem hk) x hx
  have h₂ : P.creation Q ∈ Module.End.invtSubmodule T := by
    intro x hx
    rwa [Submodule.mem_comap,show T x = _ from on_creation hd g k hx]
  have he : T.restrict (p := P.creation Q) (q := P.creation Q) h₂ = 1 :=
    LinearMap.ext fun x ↦ Subtype.ext (on_creation hd g k x.property)
  have ha : Two.Fock.inverse hd g k hg hk *
      T.restrict (p := P.polarization Q) (q := P.polarization Q) h₁ = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    change k.val.symm (T x.val (g.val y)) = x.val y
    rw [show T x.val = _ from on_polarization hd g k hg hk x.property]
    change k.val.symm (k.val (x.val (g.val.symm (g.val y)))) = _
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rw [LinearMap.det_eq_det_restrict_mul_of_isCompl (P.isCompl_polarization_creation Q hd)
    h₁ h₂,he,map_one,mul_one,← map_mul,ha,map_one]

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
