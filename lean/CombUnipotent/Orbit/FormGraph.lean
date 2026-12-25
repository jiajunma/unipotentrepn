import CombUnipotent.Orbit.WittIndex

/-! # Partial isometries preserving both J and L -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace Hermitian Analysis

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {s : Kind} {P : Submodule ℂ V}

/-- The inertia of a classical space splits over an adapted subspace. -/
theorem Adapted.signature [FiniteDimensional ℂ V] (hp : Adapted C P) :
    C.gradingSignature = hp.space.gradingSignature + hp.perp.space.gradingSignature := by
  let Q := signatureForm C
  let T := C.B.orthogonal P
  have hr {U : Submodule ℂ V} (hu : Adapted C U) : Q.rad U = ⊥ := by
    rw [Hermitian.rad,show Q.perp U = _ from hu.perpendicular,hu.compl.inf_eq_bot]
  have ho : P ≤ Q.perp T := Hermitian.perp_comm.mpr (le_of_eq hp.perpendicular.symm)
  have ht : Adapted C ⊤ := ⟨fun _ _ ↦ trivial,fun _ _ ↦ trivial⟩
  have h₁ : Q.indices ⊤ = C.gradingSignature := (zeroReal C).total_zero
  have h₂ : Q.indices P = hp.space.gradingSignature := hp.index
  have h₃ : Q.indices T = hp.perp.space.gradingSignature := hp.perp.index
  rw [← h₁,Hermitian.orthogonal_indices (k := 0) ho le_top le_top]
  · rw [h₂,h₃,show ((0,0) : Signs) = 0 from rfl,add_zero]
  · rw [hr hp,hr ht,add_zero]
  · have hd : finrank ℂ P + finrank ℂ T = finrank ℂ V :=
      Submodule.finrank_add_eq_of_isCompl hp.compl
    rw [hr hp,hr hp.perp,hr ht,finrank_bot,finrank_top,hd]

/-- A partial matching. Preservation of the positive metric implies
that each projection is injective. -/
structure FormGraph (C : ClassicalSpace V) (D : ClassicalSpace W)
    (R : Submodule ℂ (V × W)) : Prop where
  eps : C.ε = D.ε
  dot : C.d = D.d
  real : ∀ p ∈ R, (C.J p.1,D.J p.2) ∈ R
  cartan : ∀ p ∈ R, (C.L p.1,D.L p.2) ∈ R
  metric : ∀ p ∈ R, ∀ q ∈ R, C.h p.1 q.1 = D.h p.2 q.2

namespace FormGraph
variable {R : Submodule ℂ (V × W)}

theorem origin (he : C.ε = D.ε) (hd : C.d = D.d) : FormGraph C D ⊥ := by
  exact ⟨he,hd,by simp,by simp,by simp [ClassicalSpace.h]⟩

theorem scaled (C : ClassicalSpace V) (x y : V) :
    C.h (C.L x) (C.J y) = C.ε * C.B x y := by
  rw [ClassicalSpace.h,C.L_sq,C.J_sq,BilinForm.smul_left,BilinForm.smul_right]
  calc
    _ = C.ε * (C.d * C.d) * C.B x y := by ring
    _ = _ := by rw [C.d_sq,mul_one]

theorem form (h : FormGraph C D R) {p q : V × W} (hp : p ∈ R) (hq : q ∈ R) :
    C.B p.1 q.1 = D.B p.2 q.2 := by
  have ht := h.metric _ (h.cartan p hp) _ (h.real q hq)
  dsimp only at ht
  rw [scaled,scaled,← h.eps] at ht
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one C.ε_sq) ht

def left (R : Submodule ℂ (V × W)) := (fst ℂ V W).domRestrict R
def right (R : Submodule ℂ (V × W)) := (snd ℂ V W).domRestrict R

theorem fst_inj (h : FormGraph C D R) : Function.Injective (left R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  change p.val.1 = 0 at hp
  have ht := h.metric _ p.prop _ p.prop
  rw [hp,show C.h 0 0 = 0 by simp [ClassicalSpace.h]] at ht
  apply Subtype.ext; apply Prod.ext hp
  by_contra hn
  have := D.h_pos (x := p.val.2) hn
  rw [← ht,Complex.zero_re] at this
  exact this.false

theorem snd_inj (h : FormGraph C D R) : Function.Injective (right R) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  change p.val.2 = 0 at hp
  have ht := h.metric _ p.prop _ p.prop
  rw [hp,show D.h 0 0 = 0 by simp [ClassicalSpace.h]] at ht
  apply Subtype.ext; refine Prod.ext ?_ hp
  by_contra hn
  have := C.h_pos (x := p.val.1) hn
  rw [ht,Complex.zero_re] at this
  exact this.false

theorem left_space (h : FormGraph C D R) : Adapted C (range (left R)) := by
  constructor
  · rintro _ ⟨p,rfl⟩; exact ⟨⟨_,h.real _ p.prop⟩,rfl⟩
  · rintro _ ⟨p,rfl⟩; exact ⟨⟨_,h.cartan _ p.prop⟩,rfl⟩

theorem right_space (h : FormGraph C D R) : Adapted D (range (right R)) := by
  constructor
  · rintro _ ⟨p,rfl⟩; exact ⟨⟨_,h.real _ p.prop⟩,rfl⟩
  · rintro _ ⟨p,rfl⟩; exact ⟨⟨_,h.cartan _ p.prop⟩,rfl⟩

def partialEquiv (h : FormGraph C D R) : range (left R) ≃ₗ[ℂ] range (right R) :=
  (LinearEquiv.ofInjective _ h.fst_inj).symm.trans (LinearEquiv.ofInjective _ h.snd_inj)

theorem partial_apply (h : FormGraph C D R) (p : R) :
    h.partialEquiv ((left R).rangeRestrict p) = (right R).rangeRestrict p := by
  change h.partialEquiv ((LinearEquiv.ofInjective _ h.fst_inj) p) = _
  rw [partialEquiv,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem partial_preserves (h : FormGraph C D R) :
    Preserves h.left_space.space h.right_space.space h.partialEquiv := by
  have hs : Function.Surjective (left R).rangeRestrict := (LinearEquiv.ofInjective _ h.fst_inj).surjective
  refine ⟨h.eps,h.dot,fun x y ↦ ?_,fun x ↦ ?_⟩
  · obtain ⟨p,rfl⟩ := hs x
    obtain ⟨q,rfl⟩ := hs y
    rw [h.partial_apply,h.partial_apply]
    exact (h.form p.prop q.prop).symm
  · obtain ⟨p,rfl⟩ := hs x
    rw [h.partial_apply]
    exact (h.partial_apply ⟨_,h.real _ p.prop⟩).symm

theorem remaining [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (h : FormGraph C D R) (hz : C.gradingSignature = D.gradingSignature) :
    h.left_space.perp.space.gradingSignature = h.right_space.perp.space.gradingSignature := by
  rw [h.left_space.signature,h.right_space.signature,h.partial_preserves.signature] at hz
  exact add_left_cancel hz

end FormGraph
end BMSZ.Orbit
