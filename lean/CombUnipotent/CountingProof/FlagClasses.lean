import CombUnipotent.CountingProof.Isotropic
import CombUnipotent.Orbit.RealComponents
import CombUnipotent.Orbit.OrientationUnique

/-! # Complex flag classes and real points in the reduction to good parity -/

noncomputable section

namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {Q : Submodule ℂ V} {s : Kind} {xs : DualPart} {i : Branch}

theorem dim_split (h : DualOrbit xs (root s)) (hz : Form xs s C.gradingSignature) :
    finrank ℂ V = orbitDim (good xs s) (root s) + 2 * nb xs s :=
  C.gradingSignature_sum.symm.trans (form_split h hz)

private theorem zero_iff {u : DualPart} (hu : ∀ x ∈ u, 0 < x) : u.sum = 0 ↔ u = [] := by
  cases u with
  | nil => simp
  | cons a u =>
    have := hu a (by simp)
    simp; omega

/-- Exactly the exceptional case of Counting Lemma 2.17. -/
theorem split_iff (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) :
    SplitFlag C (nb xs s) ↔ (s = .D ∨ s = .Dstar) ∧ xs ≠ [] ∧ good xs s = [] := by
  have hv := dim_split h hz
  have hr := C.gradingSignature_sum.symm.trans hz.dimension
  have hx := zero_iff h.positive
  have hg : (good xs s).sum = 0 ↔ good xs s = [] := zero_iff h.good.positive
  rw [SplitFlag,hs.sign,ne_eq,← hx,← hg]
  cases s <;> norm_num [root,Orbit.orthogonal,orbitDim] at hv hr ⊢ <;> omega

theorem exceptional_split (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) :
    Exceptional xs s ↔ SplitFlag C (nb xs s) ∧ C.d = -1 := by
  rw [split_iff h hs hz,hs.eq_dot,Exceptional]
  cases s <;> norm_num [oddFree]

theorem ordinary_points (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (he : ¬ Exceptional xs s)
    (hq : C.Null Q) (hk : finrank ℂ Q = nb xs s) :
    Relevant xs s C.gradingSignature i ↔ Realized C Q := by
  rw [Relevant,and_iff_left (fun hh ↦ (he hh).elim),fits_iff_isotropic h hs rfl,← hk]
  refine ⟨?_,Realized.dim⟩
  rintro ⟨P,hp,hr⟩
  rcases C.d_cases with hd|hd
  · exact hp.realized_of_dot hq hr hd
  have hn : ¬SplitFlag C (finrank ℂ P) := by
    rw [hr,hk]
    exact fun h₀ ↦ he ((exceptional_split h hs hz).mpr ⟨h₀,hd⟩)
  exact ⟨_,hp,.single hp.null hq hr hn⟩

/-- Both labels give the same class if the complex flag variety is
connected. For a split variety order the two classes by the sign of
the transport from the first representative. -/
structure FlagClasses (C : ClassicalSpace V) (k : ℕ) (X : Branch → Submodule ℂ V) : Prop where
  null : ∀ i, C.Null (X i)
  dim : ∀ i, finrank ℂ (X i) = k
  full : ∀ Q, C.Null Q → finrank ℂ Q = k → ∃ i, SpecialMove C C.isometryGroup (X i) Q
  same : SpecialMove C C.isometryGroup (X .I) (X .II) ↔ ¬ SplitFlag C k

theorem FlagClasses.of_first (hq : C.Null Q) :
    ∃ X, FlagClasses C (finrank ℂ Q) X ∧ X .I = Q := by
  by_cases hh : SplitFlag C (finrank ℂ Q)
  · obtain ⟨R,hr,ht⟩ := hh.alternative hq
    let X : Branch → Submodule ℂ V := fun i ↦ match i with | .I => Q | .II => R
    refine ⟨X,⟨?_,?_,?_,?_⟩,rfl⟩
    · rintro (_|_) <;> first | exact hq | exact hr
    · rintro (_|_) <;> first | rfl | exact ht.dim.symm
    · intro U hu hk
      by_cases hm : SpecialMove C C.isometryGroup Q U
      · exact ⟨.I,hm⟩
      · exact ⟨.II,of_not_not (mt (hh.two hq ht hu hk.symm).mpr hm)⟩
    · refine ⟨fun h _ ↦ ?_,fun h ↦ (h hh).elim⟩
      have he := ((SpecialMove.orthogonal hh.1).mp h).unique ht hq hh.2.2
      norm_num at he
  · exact ⟨fun _ ↦ Q,⟨fun _ ↦ hq,fun _ ↦ rfl,
      fun _ hu hk ↦ ⟨.I,.single hq hu hk.symm hh⟩,iff_of_true
        ⟨1,.id _ _,fun _ ↦ rfl⟩ hh⟩,rfl⟩

end BMSZ.Counting
