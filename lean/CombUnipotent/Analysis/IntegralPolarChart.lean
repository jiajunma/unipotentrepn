import CombUnipotent.Analysis.IntegralTangentOrbit
import CombUnipotent.Classical.Equivariance
import CombUnipotent.Orbit.AdjustForm

/-! # Graded coordinates on the nondegenerate joint image and its orthogonal complement -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f g : V →ₗ[ℂ] W}

abbrev Grade (D : ClassicalSpace W) (K : Submodule ℂ W) (a : ℂ) :=
  ↥(K ⊓ Module.End.eigenspace D.S a)

def decompose {K : Submodule ℂ W} (hk : ∀ x ∈ K, D.S x ∈ K) :
    (Grade D K 1 × Grade D K (-1)) ≃ₗ[ℂ] K := by
  let p : (Grade D K 1 × Grade D K (-1)) →ₗ[ℂ] K :=
    { toFun := fun x ↦ ⟨x.1.val + x.2.val,K.add_mem x.1.prop.1 x.2.prop.1⟩
      map_add' := by intros; ext; simp; abel
      map_smul' := by intros; ext; simp [smul_add] }
  apply LinearEquiv.ofBijective p
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ h
    have he : x.val + y.val = 0 := congrArg Subtype.val h
    have ht := congrArg D.S he
    rw [map_add,Module.End.mem_eigenspace_iff.mp x.prop.2,
      Module.End.mem_eigenspace_iff.mp y.prop.2,one_smul,neg_one_smul,map_zero] at ht
    have hx : x.val = y.val := sub_eq_zero.mp (by rwa [sub_eq_add_neg])
    rw [← hx,← two_smul ℂ] at he
    have hz := (smul_eq_zero.mp he).resolve_left two_ne_zero
    exact Prod.ext (Subtype.ext hz) (Subtype.ext (hx.symm.trans hz))
  rintro ⟨x,hx⟩
  refine ⟨(⟨(2:ℂ)⁻¹ • (x + D.S x),K.smul_mem _ (K.add_mem hx (hk x hx)),?_⟩,
      ⟨(2:ℂ)⁻¹ • (x - D.S x),K.smul_mem _ (K.sub_mem hx (hk x hx)),?_⟩),?_⟩
  · apply Module.End.mem_eigenspace_iff.mpr
    rw [map_smul,map_add,D.S_sq,one_smul,add_comm]
  · apply Module.End.mem_eigenspace_iff.mpr
    rw [map_smul,map_sub,D.S_sq,neg_one_smul,← smul_neg,neg_sub]
  apply Subtype.ext
  change (2:ℂ)⁻¹ • (x + D.S x) + (2:ℂ)⁻¹ • (x - D.S x) = x
  rw [← smul_add,show (x + D.S x) + (x - D.S x) = x+x by abel,← two_smul ℂ,
    inv_smul_smul₀ two_ne_zero]

theorem decompose_apply {K : Submodule ℂ W} (hk : ∀ x ∈ K, D.S x ∈ K)
    (x : Grade D K 1) (y : Grade D K (-1)) :
    (decompose hk (x,y)).val = x.val + y.val := rfl

variable [FiniteDimensional ℂ V]

def chart (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) :
    ((V ⧸ ker f) × Grade D (ker (C.bilAdjoint D f)) 1 × Grade D (ker (C.bilAdjoint D f)) (-1))
      ≃ₗ[ℂ] W := by
  have h (x) (hx : x ∈ ker (C.bilAdjoint D f)) : D.S x ∈ ker (C.bilAdjoint D f) := by
    rw [mem_ker,← (C.mem_polarization_iff_adjoint D hd f).mp hf,mem_ker.mp hx,map_zero]
  exact (f.quotKerEquivRange.prodCongr (decompose h)).trans
    (Submodule.prodEquivOfIsCompl _ _ (C.isCompl_range_ker_bilAdjoint D f hk))

theorem chart_apply (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (x : V)
    (y : Grade D (ker (C.bilAdjoint D f)) 1) (z : Grade D (ker (C.bilAdjoint D f)) (-1)) :
    chart hd hf hk ((ker f).mkQ x,y,z) = f x + (y.val + z.val) := rfl

end BMSZ.ClassicalSpace.PolarOrbit
