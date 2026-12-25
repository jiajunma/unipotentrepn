import CombUnipotent.Orbit.ComplexComponents

/-! # Which complex isotropic components have real points? -/

noncomputable section

namespace BMSZ.Orbit
open Module ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {P Q R : Submodule ℂ V}

/-- Existence of a real representative of a specified complex flag class. -/
def Realized (C : ClassicalSpace V) (Q : Submodule ℂ V) : Prop :=
  ∃ P, Isotropic C P ∧ SpecialMove C C.isometryGroup P Q

theorem Realized.dim (h : Realized C Q) :
    ∃ P, Isotropic C P ∧ finrank ℂ P = finrank ℂ Q := by
  obtain ⟨P,hp,_,ht,_⟩ := h
  exact ⟨P,hp,ht.dim⟩

variable [FiniteDimensional ℂ V]

theorem Isotropic.unique_real (hp : Isotropic C P) (hq : Isotropic C Q)
    (h : SpecialMove C C.isometryGroup P R) (k : SpecialMove C C.isometryGroup Q R) :
    SpecialMove C C.realGroup P Q :=
  (hp.real_iff_complex hq).mpr (h.trans (k.symm le_rfl))

theorem Isotropic.realized_of_dot (hp : Isotropic C P) (hq : C.Null Q)
    (hk : finrank ℂ P = finrank ℂ Q) (hd : C.d = 1) : Realized C Q := by
  by_cases hs : SplitFlag C (finrank ℂ P)
  · obtain ⟨a,ha⟩ := FlagMove.complex_exists hp.null hq hk
    rw [Realized]
    rcases ha.signs (C := C) le_rfl with rfl|rfl
    · exact ⟨P,hp,1,ha,fun _ ↦ rfl⟩
    obtain ⟨f,hf,he,_⟩ := (Isotropic.bot C).opposite_det hs.1 hd (by
      rw [finrank_bot,← hs.2.2]; have := hs.2.1; omega)
    have hm : FlagMove C.isometryGroup P (P.map f.toLinearMap) (-1) := ⟨f,hf.1,he,rfl⟩
    exact ⟨_,hp.map hf,1,by simpa using (hm.symm (C := C) le_rfl).trans ha,fun _ ↦ rfl⟩
  · exact ⟨P,hp,.single hp.null hq hk hs⟩

/-- If L squares to -1 all real flags of the same size are in the
same special orbit, even when the complex space of flags splits. -/
theorem Isotropic.realized_iff (hp : Isotropic C P) (hk : finrank ℂ P = finrank ℂ Q)
    (hd : C.d = -1) :
    Realized C Q ↔ SpecialMove C C.isometryGroup P Q := by
  refine ⟨?_,fun h ↦ ⟨_,hp,h⟩⟩
  rintro ⟨R,hr,h⟩
  have hk' : finrank ℂ P = finrank ℂ R := by
    obtain ⟨a,ha,_⟩ := h
    exact hk.trans ha.dim.symm
  have hg : C.compactGroup ≤ C.isometryGroup := fun _ hf ↦ hf.1.1
  exact SpecialMove.trans ⟨1,(hp.connected_compact hr hd hk').mono hg,fun _ ↦ rfl⟩ h

theorem Isotropic.one_of_two (hp : Isotropic C P) (hs : SplitFlag C (finrank ℂ P))
    (hd : C.d = -1) (hq : FlagMove C.isometryGroup P Q (-1)) :
    Realized C P ∧ ¬ Realized C Q := by
  refine ⟨⟨_,hp,1,.id _ _,fun _ ↦ rfl⟩,?_⟩
  rw [hp.realized_iff hq.dim hd,SpecialMove.orthogonal hs.1]
  intro h
  have hh := h.unique hq hp.null hs.2.2
  norm_num at hh

end BMSZ.Orbit
