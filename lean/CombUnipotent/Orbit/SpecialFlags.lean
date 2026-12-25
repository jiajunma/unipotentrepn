import CombUnipotent.Orbit.FlagMove

/-! # Special orthogonal conjugacy over the two fields -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P Q R : Submodule ℂ V} {a b : ℂ}
  {G : Subgroup (V ≃ₗ[ℂ] V)}

theorem FlagMove.positive (h : FlagMove G P Q a) (hg : G ≤ C.isometryGroup)
    (hf : FlagMove G P P (-1)) : FlagMove G P Q 1 := by
  rcases h.signs hg with rfl|rfl
  · exact h
  · simpa using hf.trans h

theorem FlagMove.complex_exists (hp : C.Null P) (hq : C.Null Q)
    (hk : finrank ℂ P = finrank ℂ Q) : ∃ a, FlagMove C.isometryGroup P Q a := by
  obtain ⟨f,hf,hq⟩ := hp.conjugate hq hk
  exact ⟨_,f,hf,rfl,hq⟩

theorem FlagMove.below_half (hp : C.Null P) (hq : C.Null Q) (he : C.ε = 1)
    (hk : finrank ℂ P = finrank ℂ Q) (hn : 2 * finrank ℂ P < finrank ℂ V) :
    FlagMove C.isometryGroup P Q 1 := by
  obtain ⟨a,h⟩ := complex_exists hp hq hk
  obtain ⟨g,hg,hd,hm⟩ := Null.opposite_det C P he hn
  exact h.positive (C := C) le_rfl (of_fix hg hd hm)

theorem Isotropic.connected_compact (hp : Isotropic C P) (hq : Isotropic C Q)
    (hd : C.d = -1) (hk : finrank ℂ P = finrank ℂ Q) :
    FlagMove C.compactGroup P Q 1 := by
  obtain ⟨f,hf,hm⟩ := hp.compact_transitive hq hk
  exact ⟨f,hf,det_complexK hd ⟨hf.1.1,hf.2⟩,hm⟩

theorem Isotropic.special_iff (hp : Isotropic C P) (hq : Isotropic C Q) (he : C.ε = 1) :
    FlagMove C.realGroup P Q 1 ↔ FlagMove C.isometryGroup P Q 1 := by
  have hg : C.realGroup ≤ C.isometryGroup := inf_le_left
  refine ⟨fun h ↦ h.mono hg,fun h ↦ ?_⟩
  rcases C.d_cases with hd|hd
  · obtain ⟨f,hf,hm⟩ := hp.compact_transitive hq h.dim
    have ht : FlagMove C.realGroup P Q (LinearMap.det f.toLinearMap) := ⟨f,hf.1,rfl,hm⟩
    rcases (Null.dim_le hp.null).lt_or_eq with hn|hn
    · obtain ⟨g,hg',hd',hm'⟩ := hp.opposite_det he hd hn
      exact ht.positive hg (.of_fix hg' hd' hm')
    · exact ⟨f,hf.1,(ht.mono hg).unique h hp.null hn,hm⟩
  · exact (hp.connected_compact hq hd h.dim).mono inf_le_left

/-- G is SO for orthogonal spaces and the full isometry group for
symplectic spaces. For real flags we impose J-commutation as well. -/
def SpecialMove (C : ClassicalSpace V) (G : Subgroup (V ≃ₗ[ℂ] V))
    (P Q : Submodule ℂ V) : Prop := ∃ a, FlagMove G P Q a ∧ (C.ε = 1 → a = 1)

omit [FiniteDimensional ℂ V] in
theorem SpecialMove.orthogonal (he : C.ε = 1) :
    SpecialMove C G P Q ↔ FlagMove G P Q 1 := by
  refine ⟨?_,fun h ↦ ⟨1,h,fun _ ↦ rfl⟩⟩
  rintro ⟨a,h,ha⟩
  rwa [← ha he]

omit [FiniteDimensional ℂ V] in
theorem SpecialMove.trans (h : SpecialMove C G P Q) (k : SpecialMove C G Q R) :
    SpecialMove C G P R := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := k
  exact ⟨_,ha.trans hb,fun h ↦ by rw [he h,hf h,mul_one]⟩

theorem SpecialMove.symm (h : SpecialMove C G P Q) (hg : G ≤ C.isometryGroup) :
    SpecialMove C G Q P := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨_,ha.symm hg,he⟩

/-- The flag assertion of Counting Proposition 2.19(a). -/
theorem Isotropic.real_iff_complex (hp : Isotropic C P) (hq : Isotropic C Q) :
    SpecialMove C C.realGroup P Q ↔ SpecialMove C C.isometryGroup P Q := by
  by_cases he : C.ε = 1
  · rw [SpecialMove.orthogonal he,SpecialMove.orthogonal he,hp.special_iff hq he]
  · constructor
    · rintro ⟨a,h,e⟩; exact ⟨a,h.mono inf_le_left,e⟩
    · rintro ⟨a,h,_⟩
      obtain ⟨f,hf,hm⟩ := hp.compact_transitive hq h.dim
      exact ⟨_,⟨f,hf.1,rfl,hm⟩,fun hh ↦ (he hh).elim⟩

end BMSZ.Orbit
