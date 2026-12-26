import CombUnipotent.CountingProof.Levi

/-! # Matching the special orbits with the inducing parabolic classes -/

noncomputable section

namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P Q : Submodule ℂ V} {s : Kind} {xs : DualPart}
  {T S : Module.End ℂ V}

theorem lemma_2_17 (h : DualOrbit xs (root s)) (ht : T ∈ C.g)
    (hc : HasColumns T (bvFull xs (root s))) :
    ∃ P : Submodule ℂ V, C.Null P ∧ finrank ℂ P = nb xs s ∧
      ∀ Q, Levi.InducedAt C T (goodBV xs s) (bad xs s) Q ↔
        SpecialMove C C.isometryGroup P Q :=
  ⟨_,Levi.null ht _,inducing_dim h hc,fun _ ↦ bv_induced h ht hc⟩

theorem inducing_half (h : DualOrbit xs (root s)) (hc : HasColumns T (bvFull xs (root s)))
    (hr : root s = .D) (hg : good xs s = []) :
    inducingSpace xs s T = HalfFlag.space T := by
  have hb : HasColumns T (glRaw [] (bad xs s)) := (doubled h hr hg).mp hc
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((inducing_dim h hc).trans
    (HalfFlag.dim_space hb h.gl_sorted).symm)
  refine Levi.space_le fun i ↦ le_trans ?_ (le_iSup (HalfFlag.piece T) i)
  exact inf_le_inf_left _ (image_pow_le T (Nat.le_add_right _ _))

theorem orthogonal_even (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (he : C.ε = 1) (hc : HasColumns T (bvFull xs (root s)))
    (hr : EvenRows (bvFull xs (root s))) : root s = .D ∧ good xs s = [] := by
  have hv := hr.halfArea_eq
  have hd := hc.size.trans (C.gradingSignature_sum.symm.trans hz.dimension)
  have hk := h.size
  have hg : root s = .D := by
    rw [hs.sign] at he
    cases s <;> try rfl
    all_goals norm_num [Orbit.orthogonal] at he
    simp only [root,orbitDim] at hd
    norm_num [root] at hk
    simp only [root] at hv
    omega
  exact ⟨hg,by unfold good; rw [hg] at h hr ⊢; exact (bv_even_iff h).mp hr⟩

theorem bv_special_iff (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (ht : T ∈ C.g) (hc : HasColumns T (bvFull xs (root s)))
    (hu : S ∈ C.g) (hk : HasColumns S (bvFull xs (root s))) :
    SpecialOrbit C T S ↔
      SpecialMove C C.isometryGroup (inducingSpace xs s T) (inducingSpace xs s S) := by
  constructor
  · rintro ⟨f,hf,hd,hi⟩
    exact ⟨_,⟨f,hf,rfl,Levi.equivariant hi _⟩,hd⟩
  intro hm
  by_cases he : C.ε = 1
  · by_cases hr : EvenRows (bvFull xs (root s))
    · obtain ⟨hd,hg⟩ := orthogonal_even h hs hz he hc hr
      rw [inducing_half h hc hd hg,inducing_half h hk hd hg] at hm
      exact (very_even_special ht hu ((doubled h hd hg).mp hc) h.gl_sorted).mpr
        ⟨(doubled h hd hg).mp hk,hm⟩
    exact (special_of_odd ht hu hc hr).mpr hk
  obtain ⟨f,hf,hi⟩ := (nilpotent_isometry rfl ht hu hc).mpr hk
  exact ⟨f,hf,fun he' ↦ (he he').elim,hi⟩

/-- The rank-maximal locus over a fixed flag is contained in one
complex special orbit, also when the global shape has two branches. -/
theorem same_over (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (ht : Levi.MaximalAt C T (goodBV xs s) (bad xs s) P)
    (hu : Levi.MaximalAt C S (goodBV xs s) (bad xs s) P) : SpecialOrbit C T S := by
  obtain ⟨ht,hc,he⟩ := (bv_maximal h hs hz).mp ht
  obtain ⟨hu,hk,hf⟩ := (bv_maximal h hs hz).mp hu
  rw [bv_special_iff h hs hz ht hc hu hk,← he,← hf]
  exact ⟨1,.id _ _,fun _ ↦ rfl⟩

end BMSZ.Counting
