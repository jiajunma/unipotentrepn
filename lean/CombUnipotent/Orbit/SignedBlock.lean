import CombUnipotent.Orbit.ParabolicInertia
import Mathlib.Tactic.FieldSimp

/-! # Identification of the actual primitive row data with a signed summand -/

noncomputable section

namespace BMSZ.Orbit
open LinearMap Module ClassicalSpace Analysis
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V]

namespace DoubleLevel

variable {C : ClassicalSpace V} {X : Module.End ℂ V} {E : Submodule ℂ V}
  (h : DoubleLevel C X E 1)
include h

/-- A real isotropic vector paired nontrivially with a real vector
gives both signs on the primitive plane of length two. -/
theorem represents (hs : C.ε = -1) (r : ℝ) :
    ∃ v, (X^2) v = 0 ∧ primitive C X 1 v v = r := by
  obtain ⟨x,y,hx,hy,hjx,hjy,hxy⟩ := h.real_pair
  have hxk := mem_prelevel.mp (h.sub hx)
  have hyk := mem_prelevel.mp hy
  have hxx := h.iso x x hx hx
  have hyx := h.symm y x
  simp only [pow_one] at hxy hxx hyx
  have hd : C.d = -1 := by
    have he := h.real_square
    rwa [hs,neg_one_mul,neg_eq_iff_eq_neg] at he
  let c := ((r : ℂ) - C.B (X y) y) / (2 * C.B (X x) y)
  have hfix (u : V) (hu : C.J u = u) : conj (C.B (X u) y) = C.B (X u) y := by
    rw [← C.B_J,h.real,hu,hjy]
  have hc : conj c = c := by
    simp only [c,map_div₀,map_sub,map_mul,map_ofNat,Complex.conj_ofReal,hfix y hjy,hfix x hjx]
  have hj : C.J (y + c • x) = y + c • x := by rw [map_add,map_smulₛₗ,hjy,hjx,hc]
  refine ⟨y + c • x,by rw [map_add,map_smul,mem_ker.mp hyk,mem_ker.mp hxk]; simp,?_⟩
  rw [primitive,hj,show primitiveFactor C.d 1 = 1 by norm_num [hd,primitiveFactor,phase]]
  simp only [one_mul,pow_one,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    hyx,hxx,mul_zero,add_zero]
  unfold c
  field_simp
  ring

theorem indefinite (hs : C.ε = -1) {a : Signs} (ha : Inertia C X 1 a) :
    1 ≤ a.1 ∧ 1 ≤ a.2 := by
  obtain ⟨v,hv,h₁⟩ := h.represents hs 1
  obtain ⟨w,hw,h₂⟩ := h.represents hs (-1)
  exact ⟨ha.1.2 (frame_one (i := 1) (C := C) (δ := 1) hv (by rw [h₁]; norm_num)),
    ha.2.2 (frame_one (i := 1) (C := C) (δ := -1) hw (by rw [h₂]; norm_num))⟩

end DoubleLevel

namespace Parabolic.RealBlock

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
  {P : Parabolic U V W} {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {o : Bool} {H : ClassicalSpace (U × V × W)}
  (h : P.RealBlock C D o H)
include h

theorem length_two {a : Signs} (hk : finrank ℂ U < finrank ℂ (ker P.N))
    (ha : Inertia H P.block 1 a) (hc : a.1+a.2 = column P.block 1 - column P.block 2) :
    a.1 = a.2 := by
  have hd := h.triple
  rw [collapsed,ite_eq_right (not_le.mpr hk)] at hd
  split at hd
  · rename_i he
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at he
    have hs : H.ε = -1 := by rw [h.symmetry,h.sign,he.1]; rfl
    have hb := congrArg Triple.b hd
    have hl := congrArg Triple.c hd
    simp only at hb hl
    obtain ⟨_,_⟩ := (h.symplectic_level hk he.1 he.2).indefinite hs ha
    omega
  · simp only [Triple.mk.injEq] at hd
    omega

end Parabolic.RealBlock

namespace Parabolic.WittBlock

open SYD

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
  {P : Parabolic U V W} {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {o : Bool} {H : ClassicalSpace (U × V × W)}
  (h : P.WittBlock C D o H) {s : Kind} {E F : SYD}
include h

/-- Reading a signed diagram in the primitive-form convention. The
hypotheses specify its unsigned shape, type, signature and primitive
indices, with no assumptions about how any rows change. -/
theorem parameter (ho : orthogonal s = o)
    (he : Permitted s (finrank ℂ U) E) (hc : HasColumns P.N (cols E))
    (hE : HasRows C P.N E) (hf : Typed s F) (hs : sig F = sig E + eqPair (finrank ℂ U))
    (hg : HasColumns P.block (cols F)) (hF : HasRows H P.block F) :
    ∃! z, z ∈ choices s (finrank ℂ U) E ∧ point F = point (term s (finrank ℂ U) E z) := by
  have hcols : ∀ j, (cols F).getD j 0 = (induceComplex s (finrank ℂ U) (cols E)).getD j 0 := by
    rw [induceComplex,ho]; exact hg.unique (h.columns hc)
  have ht (j : ℕ) : value F (j+3) = value E (j+1) := h.long (hF (j+3)) (hE (j+1))
  have hd : value F 2 ≤ hd E := h.upper (i := 0) (hF 2) (hE 0)
  have hm (hk : finrank ℂ U < rows E) : (value F 1).1 = (value F 1).2 := by
    rw [← first_cols,hc.first_eq] at hk
    apply h.length_two hk (hF 1)
    rw [row_count,hg.height,hg.height]
  obtain ⟨z,hz,hh⟩ := he.recognize hf hs hcols ht hd hm
  exact ⟨z,⟨hz,hh⟩,fun w hw ↦ term_point_injective _ _ _ (hw.2.symm.trans hh)⟩

theorem signed_coefficient (ho : orthogonal s = o)
    (he : Permitted s (finrank ℂ U) E) (hc : HasColumns P.N (cols E))
    (hE : HasRows C P.N E) (hf : Typed s F) (hs : sig F = sig E + eqPair (finrank ℂ U))
    (hg : HasColumns P.block (cols F)) (hF : HasRows H P.block F)
    {m : Cycle} {p : Signs} (hm : Over s (cols E) p m) :
    inductionMap s (finrank ℂ U) m (point F) =
      m (point E) * orbitIndex H P.block (axis U V W) := by
  obtain ⟨z,⟨hz,hh⟩,_⟩ := h.parameter ho he hc hE hf hs hg hF
  rw [hh,h.coefficient ho hc he hm hz]

end Parabolic.WittBlock
end BMSZ.Orbit
