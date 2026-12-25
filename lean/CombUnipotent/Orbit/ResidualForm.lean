import CombUnipotent.Orbit.Adapted

/-! # Signature of the real residual space in a classical parabolic -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Hermitian Analysis
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {P Q : Submodule ℂ V} {s : Kind}

theorem zeroReal (C : ClassicalSpace V) : RealElement C 0 :=
  ⟨C.g.zero_mem,fun _ ↦ by simp⟩

/-- The Hermitian form H used to measure inertia, with the phase from L. -/
def signatureForm (C : ClassicalSpace V) : Hermitian V := (zeroReal C).form 0

theorem signature_apply (C : ClassicalSpace V) (x y : V) :
    (signatureForm C).B x y = C.H x y := primitive_zero _ _ _ _

theorem signature_J (C : ClassicalSpace V) (x y : V) :
    (signatureForm C).B (C.J x) (C.J y) = C.d * conj ((signatureForm C).B x y) := by
  simpa [signatureForm] using (zeroReal C).form_J 0 x y

theorem Adapted.perpendicular (h : Adapted C P) :
    (signatureForm C).perp P = C.B.orthogonal P := by
  ext x
  rw [signatureForm,RealElement.in_perp,BilinForm.mem_orthogonal_iff]
  simp only [pow_zero,one_apply_eq_self]
  constructor
  · intro hx y hy
    obtain ⟨w,rfl⟩ := C.J_surjective y
    rw [C.B_swap,hx _ ((h.J_iff _).mp hy),mul_zero]
  · intro hx y hy
    rw [C.B_swap,hx _ (h.real _ hy),mul_zero]

theorem Adapted.index [FiniteDimensional ℂ V] (h : Adapted C P) :
    (signatureForm C).indices P = h.space.gradingSignature := by
  have he (x : P) : (signatureForm h.space).val x = (signatureForm C).val (P.subtype x) := by
    rw [Hermitian.val,Hermitian.val,signature_apply,signature_apply]; rfl
  rw [← (zeroReal h.space).total_zero,RealElement.total]
  have hi (d : ℝ) := Hermitian.pullback d P.subtype he
  simp only [Submodule.range_subtype] at hi
  exact Prod.ext (hi 1).symm (hi (-1)).symm

namespace Isotropic

theorem push {h : Adapted C P} {T : Submodule ℂ P} (ht : Isotropic h.space T) :
    Isotropic C (T.map P.subtype) := by
  refine ⟨Intertwines.image (fun _ ↦ rfl) ht.real,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ht.null x hx y hy

theorem extend (hp : Isotropic C P) {T : Submodule ℂ (middle C P)}
    (ht : Isotropic hp.adapted.space T) :
    Isotropic C (P ⊔ T.map (middle C P).subtype) :=
  hp.sup ht.push ((Submodule.map_subtype_le _ _).trans (middle_le C P))

variable [FiniteDimensional ℂ V]

theorem extend_dim (hp : Isotropic C P) (T : Submodule ℂ (middle C P)) :
    finrank ℂ (P ⊔ T.map (middle C P).subtype : Submodule ℂ V) =
    finrank ℂ P + finrank ℂ T := by
  have hd : Disjoint P (T.map (middle C P).subtype) :=
    hp.plane.compl.disjoint.mono le_sup_left (Submodule.map_subtype_le _ _)
  rw [Hermitian.dim_sup hd,Submodule.finrank_map_subtype_eq]

omit [FiniteDimensional ℂ V] in
theorem rad (hp : Isotropic C P) : (signatureForm C).rad P = P := by
  refine inf_eq_left.mpr ?_
  intro x hx
  exact (zeroReal C).in_perp.mpr fun y hy ↦ hp.null _ hx _ (hp.real _ hy)

/-- The actual orthogonal middle term has signature (p-k,q-k).
There is no assumption on the Witt index. -/
theorem signature (hp : Isotropic C P) :
    C.gradingSignature = hp.adapted.space.gradingSignature + (finrank ℂ P,finrank ℂ P) := by
  let F := signatureForm C
  let T := middle C P
  have ho : P ≤ F.perp T := by
    rw [Hermitian.perp_comm]
    intro x hx
    apply (zeroReal C).in_perp.mpr
    intro y hy
    change C.B x (C.J y) = 0
    rw [C.B_swap,hx _ (Submodule.mem_sup_left (hp.real _ hy)),mul_zero]
  have hx : F.rad P = P := hp.rad
  have ha := F.index_rank P
  rw [hx] at ha
  have he : F.indices P = (0,0) := by
    simp only [Hermitian.indices,Prod.mk.injEq]
    omega
  have hf : F.indices T = hp.adapted.space.gradingSignature := hp.adapted.index
  have hs := hp.adapted.space.gradingSignature_sum
  rw [← hf,Hermitian.indices] at hs
  change F.index 1 T + F.index (-1) T = finrank ℂ T at hs
  have ht := F.index_rank T
  have hn : finrank ℂ (F.rad T) = 0 := by omega
  have hz : finrank ℂ (F.rad ⊤) = 0 := by
    change finrank ℂ ((zeroReal C).form 0 |>.rad ⊤) = 0
    rw [RealElement.rad_top,pow_zero,show (1 : Module.End ℂ V) = LinearMap.id from rfl,
      ker_id,finrank_bot]
  have hall : F.indices ⊤ = C.gradingSignature := (zeroReal C).total_zero
  rw [← hall,Hermitian.orthogonal_indices (k := finrank ℂ P) ho le_top le_top]
  · rw [he,hf,show ((0,0) : Signs) = 0 from rfl,zero_add]
  · rw [hx,hz,zero_add]
  · have hd : finrank ℂ T + 2 * finrank ℂ P = finrank ℂ V := hp.dimension
    rw [hx,hn,hz,finrank_top]; omega

theorem bounds (hp : Isotropic C P) :
    finrank ℂ P ≤ C.gradingSignature.1 ∧ finrank ℂ P ≤ C.gradingSignature.2 := by
  rw [hp.signature]
  exact ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩

end Isotropic
end BMSZ.Orbit
