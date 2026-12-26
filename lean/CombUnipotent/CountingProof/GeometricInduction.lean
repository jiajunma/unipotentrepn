import CombUnipotent.CountingProof.LeviClasses
import CombUnipotent.Orbit.GeometricInduction

/-! # Geometric induction in Counting Lemma 2.17 and Proposition 2.19 -/

noncomputable section

namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit ClassicalSpace Levi Zariski

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P Q : Submodule ℂ V} {s : Kind} {xs : DualPart}
  {T S : Module.End ℂ V} {M : Branch → Module.End ℂ V}

theorem geometric_induction (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) :
    GeometricAt C T (goodBV xs s) (bad xs s) P ↔ InducedAt C T (goodBV xs s) (bad xs s) P := by
  by_cases hn : (locus C P (goodBV xs s) (bad xs s)).Nonempty
  · obtain ⟨X,hm⟩ := bv_over h hs hz hn.some_mem.2.null hn.some_mem.2.block.size.symm
    exact geometric_iff (bvCols_spec h.good).sorted h.gl_sorted (Set.Subset.refl _) hn
      (fun _ ↦ fibre_le) hm (fun _ _ ↦ same_over h hs hz)
  refine ⟨fun k ↦ (hn k.1).elim,?_⟩
  rintro ⟨X,_,hx,hf,_⟩
  exact (hn ⟨X,hx,hf⟩).elim

/-- The orbit and its flag class are determined by geometric induction
alone. Neither the ambient Jordan shape nor the skew condition is an
assumption on the candidate representative. -/
theorem eq_2_11_geometric (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) :
    GeometricAt C T (goodBV xs s) (bad xs s) P ↔
      T ∈ C.g ∧ HasColumns T (bvFull xs (root s)) ∧
        SpecialMove C C.isometryGroup (inducingSpace xs s T) P := by
  rw [geometric_induction h hs hz]
  constructor
  · intro k
    obtain ⟨U,ho,hm⟩ := k
    obtain ⟨hu,hk,he⟩ := (bv_maximal h hs hz).mp hm
    have ht := ho.symm.skew hu
    have hc := ho.symm.columns hk
    exact ⟨ht,hc,by rw [he]; exact (bv_special_iff h hs hz ht hc hu hk).mp ho⟩
  rintro ⟨ht,hc,he⟩
  exact (bv_induced h ht hc).mpr he

/-- The geometric orbit is dense and relatively open on each
individual translate of the nilradical. -/
theorem geometric_fibre (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature)
    (hu : S ∈ locus C P (goodBV xs s) (bad xs s)) :
    (GeometricAt C T (goodBV xs s) (bad xs s) P ↔ DenseOrbit C T (fibre C P S)) ∧
    (GeometricAt C T (goodBV xs s) (bad xs s) P →
      OpenIn (fibre C P S) {U | U ∈ fibre C P S ∧ SpecialOrbit C T U}) := by
  obtain ⟨X,hm⟩ := bv_over h hs hz hu.2.null hu.2.block.size.symm
  rw [geometric_induction h hs hz]
  exact ⟨(geometric_iff (bvCols_spec h.good).sorted h.gl_sorted (fibre_le hu)
    ⟨S,fibre_mem hu.1 P⟩ (fun _ hk _ hl ↦ ⟨hl.1,hl.2.trans hk.2⟩)
    hm (fun _ _ ↦ same_over h hs hz)).symm,fun k ↦
      k.open_in (bvCols_spec h.good).sorted h.gl_sorted (fibre_le hu)
        (fun _ _ ↦ same_over h hs hz)⟩

theorem geometric_open (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (k : GeometricAt C T (goodBV xs s) (bad xs s) P) :
    OpenIn (locus C P (goodBV xs s) (bad xs s))
      {U | U ∈ locus C P (goodBV xs s) (bad xs s) ∧ SpecialOrbit C T U} :=
  ((geometric_induction h hs hz).mp k).open_in (bvCols_spec h.good).sorted h.gl_sorted
    (Set.Subset.refl _) (fun _ _ ↦ same_over h hs hz)

theorem lemma_2_17_geometric (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (ht : T ∈ C.g) (hc : HasColumns T (bvFull xs (root s))) :
    ∃ P : Submodule ℂ V, C.Null P ∧ finrank ℂ P = nb xs s ∧
      GeometricAt C T (goodBV xs s) (bad xs s) P ∧
      ∀ Q, GeometricAt C T (goodBV xs s) (bad xs s) Q ↔
        SpecialMove C C.isometryGroup P Q := by
  obtain ⟨P,hp,hd,hr⟩ := lemma_2_17 h ht hc
  have hk (Q) := (geometric_induction (T := T) h hs hz).trans (hr Q)
  exact ⟨P,hp,hd,(hk P).mpr ⟨1,.id _ _,fun _ ↦ rfl⟩,hk⟩

theorem prop_2_19_a_geometric (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (hp : Isotropic C P) (hq : Isotropic C Q)
    (ha : GeometricAt C T (goodBV xs s) (bad xs s) P)
    (hb : GeometricAt C T (goodBV xs s) (bad xs s) Q) : SpecialMove C C.realGroup P Q := by
  obtain ⟨ht,hc,_⟩ := (eq_2_11_geometric h hs hz).mp ha
  exact prop_2_19_a h ht hc hp hq ((geometric_induction h hs hz).mp ha)
    ((geometric_induction h hs hz).mp hb)

theorem LeviClasses.prop_2_19_b_geometric (hm : LeviClasses C xs s M)
    (h : DualOrbit xs (root s)) (hs : RowType C s 0) (hz : Form xs s C.gradingSignature) (i : Branch) :
    (∃ P, Isotropic C P ∧ GeometricAt C (M i) (goodBV xs s) (bad xs s) P) ↔
      ((oddFree s ∧ nb xs s ≤ C.gradingSignature.1 ∧ nb xs s ≤ C.gradingSignature.2) ∨
        oddFree s = false) ∧ (Exceptional xs s → i = .I) := by
  simp_rw [geometric_induction h hs hz]
  exact hm.prop_2_19_b h hz i

end BMSZ.Counting
