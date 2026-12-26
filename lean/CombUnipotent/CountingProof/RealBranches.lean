import CombUnipotent.CountingProof.VeryEven
import CombUnipotent.Orbit.RealDoubled

/-! # Real representatives of the special branches in Counting (2.11) -/

noncomputable section

namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit ClassicalSpace HalfFlag

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {s : Kind} {xs : DualPart}
  {M : Branch → Module.End ℂ V} {T U : Module.End ℂ V}

theorem MatrixClasses.points (hm : MatrixClasses C xs s M)
    (h : DualOrbit xs (root s)) (hs : RowType C s 0) (hr : root s = .D)
    (hg : good xs s = []) (i : Branch) :
    Relevant xs s C.gradingSignature i ↔ ∃ S, RealElement C S ∧ SpecialOrbit C (M i) S := by
  have he : C.ε = 1 := by rw [hs.sign]; cases s <;> first | rfl | contradiction
  exact (hm.real i).trans (real_doubled_iff hs he (hm.skew i)
    ((doubled h hr hg).mp (hm.shape i)) h.gl_sorted).symm

theorem exceptional_real_orbits (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (he : Exceptional xs s) :
    ∃ M, MatrixClasses C xs s M ∧ ¬ SpecialOrbit C (M .I) (M .II) ∧
      ∀ i, (∃ S, RealElement C S ∧ SpecialOrbit C (M i) S) ↔ i = .I := by
  obtain ⟨M,hm,hn,_⟩ := exceptional_matrices h hs hz he
  exact ⟨M,hm,hn,fun i ↦ (hm.points h hs (by rw [he.1]; rfl) he.2.2 i).symm.trans
    (unique_relevant h hz he)⟩

theorem bv_even_iff (h : DualOrbit xs .D) :
    EvenRows (bvFull xs .D) ↔ goodRows xs .D = [] := by
  rw [evenRows_iff (bvFull_sorted xs h.sorted .D),← very_even_good_empty,very_even_iff h]
  simp only [row_diagram]

/-- In the presence of the good part there is a single complex SO
orbit, even for a mixed-parity dual partition. -/
theorem special_mixed_D (h : DualOrbit xs .D) (hg : goodRows xs .D ≠ [])
    (ht : T ∈ C.g) (hu : U ∈ C.g) (hc : HasColumns T (bvFull xs .D)) :
    SpecialOrbit C T U ↔ HasColumns U (bvFull xs .D) :=
  special_of_odd ht hu hc (mt (bv_even_iff h).mp hg)

end BMSZ.Counting
