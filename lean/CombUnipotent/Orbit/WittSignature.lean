import CombUnipotent.Orbit.PrimitiveType
import CombUnipotent.Orbit.SignedBlock

/-!
# Reading an induced signed diagram from the matrices

The real nilpotent supplies both diagrams and both signatures. In
particular the parity of the size of the GL block and the (9.34)
inequality are consequences of the Witt decomposition.
-/

noncomputable section

namespace BMSZ.Orbit

open LinearMap Module ClassicalSpace SYD Analysis

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- A J-stable subspace is even-dimensional in quaternionic type,
without any assumption on the restriction of the classical form. -/
theorem stable_even [FiniteDimensional ℂ V] {C : ClassicalSpace V} {K : Submodule ℂ V}
    (hj : C.ε * C.d = -1) (hk : Hermitian.Stable C.J K) : finrank ℂ K % 2 = 0 := by
  let Z : LinearMap.BilinForm ℂ V := LinearMap.comp C.B C.L
  have hz : (Z.restrict K).Nondegenerate := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    have he : C.h x x = 0 := hx ⟨_,hk x x.property⟩
    apply Subtype.ext
    by_contra hn
    have hh := C.h_pos (x := x.val) hn
    rw [he,Complex.zero_re] at hh
    exact hh.false
  apply skew_even hz
  intro x y
  change C.B (C.L x) y = -C.B (C.L y) x
  rw [C.L_move,C.B_swap (C.L y) x.val,← mul_assoc,mul_comm C.d,hj,neg_one_mul]

namespace Parabolic

def inclusion (U V W : Type*) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] : V →ₗ[ℂ] U × V × W :=
  (inr ℂ U (V × W)).comp (inl ℂ V W)

@[simp] theorem inclusion_apply (x : V) : inclusion U V W x = (0,x,0) := rfl

theorem dim_inclusion : finrank ℂ (range (inclusion U V W)) = finrank ℂ V := by
  apply LinearMap.finrank_range_of_inj
  intro x y he
  exact congrArg (fun v : U × V × W ↦ v.2.1) he

namespace WittBlock

variable {P : Parabolic U V W} {C : ClassicalSpace V} {D : U →ₗ[ℂ] W →ₗ[ℂ] ℂ}
  {o : Bool} {H : ClassicalSpace (U × V × W)} {s : Kind} {l : ℕ}
  (h : P.WittBlock C D o H)

theorem source (h : P.WittBlock C D o H) : RealElement C P.N := ⟨h.middle,h.middle_real⟩
theorem target (h : P.WittBlock C D o H) : RealElement H P.block := ⟨h.lie,h.real⟩

include h

theorem target_type (hs : RowType C s 0) : RowType H s 0 := by
  constructor <;> simp only [h.symmetry,h.dot,hs.dot,hs.square]

theorem signs (hs : RowType C s 0) : orthogonal s = o := by
  have he := hs.sign.symm.trans h.sign
  cases ho : orthogonal s <;> cases o <;> norm_num [ho] at he <;> rfl

theorem inclusion_form (x y : V) :
    H.H (inclusion U V W x) (inclusion U V W y) = C.H x y := by
  rw [ClassicalSpace.H,ClassicalSpace.H,h.dot,h.form,witt,h.coordinates]
  simp

theorem axis_perp : axis U V W ≤ (h.target.form 0).perp (range (inclusion U V W)) := by
  apply Hermitian.perp_comm.mpr
  rintro _ ⟨x,rfl⟩ y hy
  rw [RealElement.form_apply,primitive_zero,ClassicalSpace.H,h.form,witt,
    mem_axis.mp (h.stable y hy)]
  simp

theorem axis_rad : (h.target.form 0).rad (axis U V W) = axis U V W := by
  apply inf_eq_left.mpr
  intro x hx y hy
  rw [RealElement.form_apply,primitive_zero,ClassicalSpace.H,
    h.null_axis hx (congrArg Prod.snd (mem_axis.mp (h.stable y hy))),mul_zero]

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem middle_signature :
    (h.target.form 0).indices (range (inclusion U V W)) = C.gradingSignature := by
  have he (v : V) : (h.source.form 0).val v =
      (h.target.form 0).val (inclusion U V W v) := by
    simp only [Hermitian.val,RealElement.form_apply,primitive_zero,h.inclusion_form]
  rw [← h.source.total_zero]
  exact Prod.ext (Hermitian.pullback 1 _ he).symm (Hermitian.pullback (-1) _ he).symm

theorem signature : H.gradingSignature = C.gradingSignature + eqPair (finrank ℂ U) := by
  let Q := h.target.form 0
  let T := range (inclusion U V W)
  have ha := Q.index_rank (axis U V W)
  have hb := Q.index_rank T
  have hz : Q.rad (axis U V W) = axis U V W := h.axis_rad
  rw [hz] at ha
  have he : Q.indices (axis U V W) = (0,0) := by
    simp only [Hermitian.indices,Prod.mk.injEq]
    omega
  have hm : Q.indices T = C.gradingSignature := h.middle_signature
  have hs := C.gradingSignature_sum
  rw [← hm,Hermitian.indices] at hs
  have ht : finrank ℂ T = finrank ℂ V := dim_inclusion
  have hn : finrank ℂ (Q.rad T) = 0 := by omega
  have hf : finrank ℂ (Q.rad ⊤) = 0 := by
    change finrank ℂ ((h.target.form 0).rad ⊤) = 0
    rw [h.target.rad_top,pow_zero,show (1 : Module.End ℂ (U × V × W)) = LinearMap.id from rfl,
      ker_id,finrank_bot]
  rw [← h.target.total_zero,RealElement.total,
    Hermitian.orthogonal_indices (k := finrank ℂ U) h.axis_perp le_top le_top]
  · rw [he,h.middle_signature,show ((0,0) : Signs) = 0 from rfl,zero_add]; rfl
  · rw [hf,hz,dim_axis,zero_add]
  · rw [hf,hz,dim_axis,hn,ht,finrank_top,finrank_prod,finrank_prod,h.dual_dim]; omega

theorem permitted (hs : RowType C s 0) (he : P.N ^ l = 0) (hp : 0 < finrank ℂ U) :
    Permitted s (finrank ℂ U) (h.source.read l) := by
  refine ⟨h.source.read_typed hs l,hp,?_,?_⟩
  · rw [← second_cols]
    exact h.bound (h.source.read_columns he)
  · intro hq
    rw [← dim_axis (V := V) (W := W)]
    exact stable_even (C := H) (by rw [h.symmetry,h.dot,hs.square,ite_eq_left hq]) h.stable

omit [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] h in
theorem nilpotence_bound (he : P.N^l = 0) : P.block^(l+2) = 0 := by
  rw [block_pow,he]; simp

/-- Actual matrix version of the signed calculation used in Proposition 9.5. -/
theorem induction (hs : RowType C s 0) (he : P.N ^ l = 0) (hp : 0 < finrank ℂ U) :
    ∃! z, z ∈ choices s (finrank ℂ U) (h.source.read l) ∧
      point (h.target.read (l+2)) = point (term s (finrank ℂ U) (h.source.read l) z) := by
  obtain ⟨_,hc,hsg,hE⟩ := h.source.diagram_spec hs he
  obtain ⟨hf,hg,hsg',hF⟩ := h.target.diagram_spec (h.target_type hs) (nilpotence_bound he)
  exact h.parameter (h.signs hs) (h.permitted hs he hp) hc hE hf
    (by rw [hsg',hsg,h.signature]) hg hF

theorem induction_index (hs : RowType C s 0) (he : P.N^l = 0) (hp : 0 < finrank ℂ U) :
    inductionMap s (finrank ℂ U) (basis (h.source.read l)) (point (h.target.read (l+2))) =
      orbitIndex H P.block (axis U V W) := by
  obtain ⟨z,⟨hz,hh⟩,_⟩ := h.induction hs he hp
  rw [hh,inductionMap_basis,SYD.coefficient hz,h.multiplicity (h.signs hs)
    (h.source.read_columns he),first_cols]

end WittBlock
end Parabolic
end BMSZ.Orbit
