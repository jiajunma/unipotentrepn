import CombUnipotent.Orbit.Primitive
import CombUnipotent.Orbit.ParabolicIndex
import CombUnipotent.Orbit.SignedRecognition

/-!
# Signed rows of length at least three in Appendix A

The minus sign from the off-diagonal adjoint exactly cancels the sign
of the two-step change of the primitive normalization.
-/

noncomputable section

namespace BMSZ.Orbit

open LinearMap Module ClassicalSpace Analysis

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem pow_on_ker {N : Module.End ℂ V} {x : V} (hx : N x = 0) (i : ℕ) :
    (N^(i+1)) x = 0 := by rw [pow_succ,Module.End.mul_eq_comp,comp_apply,hx,map_zero]

/-- A positive power cannot see a change of the argument by a kernel vector. -/
theorem primitive_of_sub_mem {C : ClassicalSpace V} {N : Module.End ℂ V}
    (hn : N ∈ C.g) (hr : C.IsReal N) {x y : V} (hxy : x - y ∈ ker N) (i : ℕ) :
    primitive C N (i+1) x x = primitive C N (i+1) y y := by
  have he := pow_on_ker (mem_ker.mp hxy) i
  rw [map_sub,sub_eq_zero] at he
  rw [primitive,primitive,he]
  congr 1
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub,skew_pow hn,comm_pow (f := C.J) (fun v ↦ (hr v).symm),
    map_sub,he,sub_self,map_zero,map_zero,mul_zero]

namespace Parabolic

variable {P : Parabolic U V W} {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {o : Bool} {H : ClassicalSpace (U × V × W)}

/-- In the J-stable Witt decomposition the middle projection intertwines J. -/
structure WittBlock (P : Parabolic U V W) (C : ClassicalSpace V) (D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    (o : Bool) (H : ClassicalSpace (U × V × W)) : Prop extends P.RealBlock C D o H where
  dot : H.d = C.d
  coordinates : ∀ z, (H.J z).2.1 = C.J z.2.1

namespace WittBlock

variable (h : P.WittBlock C D o H)
include h

theorem middle_J (z : U × V × W) : P.middle (H.J z) = C.J (P.middle z) := by
  change (P.block (H.J z)).2.1 = C.J (P.block z).2.1
  rw [← h.real,h.coordinates]

theorem middle_real : C.IsReal P.N := by
  intro v
  have hz : (H.J (0,v,0)).2.2 = 0 := by
    apply h.dual
    intro u
    obtain ⟨x,hx⟩ := H.J_surjective (u,0,0)
    have hxa : H.J x ∈ axis U V W := by rw [hx,mem_axis]; rfl
    have hxx := h.stable _ hxa
    rw [H.J_sq] at hxx
    have hne : H.ε * H.d ≠ 0 := mul_ne_zero
      (left_ne_zero_of_mul_eq_one H.ε_sq) (left_ne_zero_of_mul_eq_one H.d_sq)
    have he := h.null_axis (((axis U V W).smul_mem_iff hne).mp hxx)
      (show ((0,v,0) : U × V × W).2.2 = 0 from rfl)
    have hb := H.B_J x (0,v,0)
    rw [he,map_zero,hx,h.form,witt] at hb
    simpa using hb
  have hJ := h.middle_J (0,v,0)
  rw [middle_apply,h.coordinates,hz] at hJ
  simpa using hJ.symm

theorem block_pair (v : V) (z : U × V × W) :
    H.B (P.columnMap v) z = -C.B v (P.middle z) := by
  rw [h.form,witt,columnMap_apply,middle_apply,map_add]
  simp only [map_zero,mul_zero,add_zero]
  linear_combination h.adjoint v z.2.2 + h.middle v z.2.1

theorem primitive_shift (i : ℕ) (x y : U × V × W) :
    primitive H P.block (i+2) x y = primitive C P.N i (P.middle x) (P.middle y) := by
  rw [primitive,primitive,h.dot,primitiveFactor_two,block_pow,comp_apply,comp_apply,
    h.block_pair,h.middle_J,neg_mul_neg]

variable [FiniteDimensional ℂ V]

theorem ker_shift (i : ℕ) (z : U × V × W) :
    (P.block^(i+2+1)) z = 0 ↔ (P.N^(i+1)) (P.middle z) = 0 := by
  rw [block_pow P (i+1),comp_apply,comp_apply,← mem_ker,ker_columnMap]
  constructor
  · intro hz
    apply Submodule.disjoint_def.mp h.disjoint _ hz
    rw [pow_succ',Module.End.mul_eq_comp,comp_apply]
    exact ⟨_,rfl⟩
  · exact fun hz ↦ hz.symm ▸ P.residual.zero_mem

theorem upper {i : ℕ} {a b : Signs} (ha : Inertia H P.block (i+2) a)
    (hb : Inertia C P.N i b) : a ≤ b :=
  ha.mono hb P.middle fun z hz ↦ ⟨(h.ker_shift i z).mp hz,(h.primitive_shift i z z).symm⟩

theorem section_mod_ker :
    ∃ f : V →ₗ[ℂ] U × V × W, ∀ v, P.middle (f v) - v ∈ ker P.N := by
  let L := P.middle.coprod (ker P.N).subtype
  have ht : range L = ⊤ := by
    rw [range_coprod,Submodule.range_subtype]
    exact h.full h.disjoint
  obtain ⟨g,hg⟩ := L.exists_rightInverse_of_surjective ht
  refine ⟨(LinearMap.fst ℂ _ _).comp g,?_⟩
  intro v
  have he := LinearMap.congr_fun hg v
  rw [comp_apply,coprod_apply,id_apply] at he
  change P.middle (g v).1 - v ∈ ker P.N
  nth_rw 2 [← he]
  simp

theorem long {i : ℕ} {a b : Signs}
    (ha : Inertia H P.block (i+3) a) (hb : Inertia C P.N (i+1) b) : a = b := by
  obtain ⟨f,hf⟩ := h.section_mod_ker
  refine le_antisymm (h.upper ha hb) (hb.mono ha f ?_)
  intro v hv
  rw [h.ker_shift (i+1),h.primitive_shift (i+1),primitive_of_sub_mem h.middle h.middle_real (hf v) i]
  have he := pow_on_ker (mem_ker.mp (hf v)) (i+1)
  rw [map_sub,hv,sub_zero] at he
  exact ⟨he,rfl⟩

end WittBlock
end Parabolic
end BMSZ.Orbit
