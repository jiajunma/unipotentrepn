import CombUnipotent.Orbit.VeryEvenInduction
import CombUnipotent.Orbit.ComplexExistence
import CombUnipotent.CountingProof.RelevanceFlags

/-! # The two matrix orbits and their inducing flags in Counting (2.11) -/

noncomputable section

namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit ClassicalSpace HalfFlag

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P Q : Submodule ℂ V} {s : Kind} {xs : DualPart}
  {T : Module.End ℂ V}

/-- Zero columns are immaterial when passing between the two conventions. -/
theorem doubled (h : DualOrbit xs (root s)) (hr : root s = .D) (hg : good xs s = []) :
    HasColumns T (bvFull xs (root s)) ↔ HasColumns T (glRaw [] (bad xs s)) := by
  unfold good at hg
  unfold bad
  rw [hr] at hg h ⊢
  refine ⟨very_even_columns h hg,fun ht ↦ of_height ht.nilpotent ?_⟩
  intro i
  rw [← ht.height,h.bv_columns,hg]
  rfl

/-- Proposition 2.19(a) at the level of two real flags inducing a
specified matrix orbit, with no assumption on their relative position. -/
theorem unique_real_inducing (ht : T ∈ C.g) (hc : HasColumns T (glRaw [] xs))
    (hs : xs.SortedGE) (hp : Isotropic C P) (hq : Isotropic C Q)
    (h : InductionAt C T xs P) (k : InductionAt C T xs Q) :
    SpecialMove C C.realGroup P Q :=
  (hp.real_iff_complex hq).mpr (((orbit_iff ht hc hs).mp h).symm le_rfl |>.trans
    ((orbit_iff ht hc hs).mp k))

/-- Choose matrix representatives for *both* classes of flags. Each
matrix orbit induces at precisely the flags of its own class. The
relevance test concerns the flag, not a real point in the matrix orbit. -/
structure MatrixClasses (C : ClassicalSpace V) (xs : DualPart) (s : Kind)
    (M : Branch → Module.End ℂ V) : Prop where
  skew : ∀ i, M i ∈ C.g
  shape : ∀ i, HasColumns (M i) (bvFull xs (root s))
  flags : FlagClasses C (nb xs s) (fun i ↦ space (M i))
  above : ∀ i P, InductionAt C (M i) (bad xs s) P ↔ SpecialMove C C.isometryGroup (space (M i)) P
  full : ∀ T ∈ C.g, HasColumns T (bvFull xs (root s)) → ∃ i, SpecialOrbit C (M i) T
  same : SpecialOrbit C (M .I) (M .II) ↔ ¬ SplitFlag C (nb xs s)
  real : ∀ i, Relevant xs s C.gradingSignature i ↔ ∃ P, Isotropic C P ∧ InductionAt C (M i) (bad xs s) P

/-- The exceptional assertion of Lemma 2.17 together with the real
point test in Proposition 2.19(b), starting with any one matrix of the
specified shape. -/
theorem matrix_classes_of_one (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (hr : root s = .D) (hg : good xs s = [])
    (ht : T ∈ C.g) (hc : HasColumns T (bvFull xs (root s))) :
    ∃ M, MatrixClasses C xs s M := by
  obtain ⟨X,hx,_,hrx⟩ := prop_2_19_classes h hs hz
  have hb : (bad xs s).SortedGE := h.gl_sorted
  have ha := (doubled h hr hg).mp hc
  choose M hm hk he using fun i ↦ over_flag ht ha hb (hx.null i) (hx.dim i)
  have hx' : (fun i ↦ space (M i)) = X := funext he
  refine ⟨M,hm,fun i ↦ (doubled h hr hg).mpr (hk i),by rwa [hx'],
    fun i _ ↦ orbit_iff (hm i) (hk i) hb,?_,?_,?_⟩
  · intro S hu hl
    have hc' := (doubled h hr hg).mp hl
    obtain ⟨i,hi⟩ := hx.full _ (null hu) (dim_space hc' hb)
    exact ⟨i,(very_even_special (hm i) hu (hk i) hb).mpr ⟨hc',by rwa [he]⟩⟩
  · rw [very_even_special (hm .I) (hm .II) (hk .I) hb,and_iff_right (hk .II),he,he]
    exact hx.same
  · intro i
    rw [real_iff (hm i) (hk i) hb,he]
    exact hrx i

theorem bv_matrix (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) :
    ∃ T ∈ C.g, HasColumns T (bvFull xs (root s)) :=
  h.matrix (by rw [hs.sign]; cases s <;> rfl) (hz.dimension.symm.trans C.gradingSignature_sum)

/-- Construct both classes directly from the dual partition and
the ambient space. No orbit representative needs to be given. -/
theorem matrix_classes (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (hr : root s = .D) (hg : ∀ x ∈ xs, x%2 = 0) :
    ∃ M, MatrixClasses C xs s M := by
  obtain ⟨T,ht,hc⟩ := bv_matrix h hs hz
  exact matrix_classes_of_one h hs hz hr (by rw [good,hr]; exact very_even_good_empty.mp hg) ht hc

/-- Counting Lemma 2.17 and Proposition 2.19(b) for the exceptional
case, with actual skew matrices and the real inducing flag condition. -/
theorem exceptional_matrices (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (he : Exceptional xs s) :
    ∃ M, MatrixClasses C xs s M ∧ ¬ SpecialOrbit C (M .I) (M .II) ∧
      ∀ i, (∃ P, Isotropic C P ∧ InductionAt C (M i) (bad xs s) P) ↔ i = .I := by
  obtain ⟨M,hm⟩ := matrix_classes h hs hz (by rw [he.1]; rfl) (exceptional_iff.mp he).2.2
  exact ⟨M,hm,fun h₀ ↦ hm.same.mp h₀ ((exceptional_split h hs hz).mp he).1,
    fun i ↦ (hm.real i).symm.trans (unique_relevant h hz he)⟩

end BMSZ.Counting
