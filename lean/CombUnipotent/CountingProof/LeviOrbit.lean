import CombUnipotent.CountingProof.GeometricInduction
import CombUnipotent.CountingProof.Imaginary
import CombUnipotent.Orbit.LeviRadical

/-! # Counting (2.11) on the actual product orbit plus the nilradical -/

noncomputable section

namespace BMSZ
open Module Orbit ClassicalSpace Levi Zariski
open Analysis (Kind)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {s : Kind} {xs : DualPart}
  {T : Module.End ℂ V}

/-- The Levi orbit uses the connected classical group on the middle block. -/
def Orbit.Isotropic.inductionSet (hp : Isotropic C P)
    (A : Module.End ℂ P) (N : Module.End ℂ (Isotropic.middle C P)) :
    Set (Module.End ℂ V) :=
  {S | ∃ (a : P ≃ₗ[ℂ] P) (N' : Module.End ℂ (Isotropic.middle C P)), SpecialOrbit hp.adapted.space N N' ∧
    ∃ X ∈ strict C P, S = hp.diagonal (a.conj A) N' + X}

namespace Counting
open DualPart

theorem single_good (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (ht : T ∈ C.g) (hc : HasColumns T (goodBV xs s)) :
    SingleOrbit C T (goodBV xs s) := by
  cases s with
  | C | Cstar | M => exact SingleOrbit.of_symplectic hs.sign ht hc
  | D | Dstar => exact single_D h.good ht hc
  | B =>
    refine SingleOrbit.of_odd (fun he ↦ ?_) ht hc
    exact (bv_first_gt_second h.good (.inl rfl) (fun e ↦ by contradiction)).ne (he 0).symm

variable (hp : Isotropic C P) {A : Module.End ℂ P} {N : Module.End ℂ (Isotropic.middle C P)}

theorem inductionSet_eq (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hb : HasColumns A (bad xs s)) (hn : N ∈ hp.adapted.space.g)
    (hc : HasColumns N (goodBV xs s)) :
    hp.inductionSet A N = locus C P (goodBV xs s) (bad xs s) := by
  ext S
  rw [hp.locus_iff]
  constructor
  · rintro ⟨a,N',ho,hX⟩
    exact ⟨_,_,hb.conj a,ho.skew hn,ho.columns hc,hX⟩
  rintro ⟨A',N',ha,hn',hc',hX⟩
  obtain ⟨a,ha⟩ := (Jordan.similar_iff hb).mpr ha
  have he : a.conj A = A' := by
    apply LinearMap.ext
    intro x
    change a (A (a.symm x)) = A' x
    rw [← ha,a.apply_symm_apply]
  exact ⟨a,N',(single_good h (hp.adapted.row hs) hn hc).full _ hn' hc',by rwa [he]⟩

theorem eq_2_11_diagonal (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (hb : HasColumns A (bad xs s))
    (hn : N ∈ hp.adapted.space.g) (hc : HasColumns N (goodBV xs s)) :
    DenseOrbit C T (hp.inductionSet A N) ↔
      T ∈ C.g ∧ HasColumns T (bvFull xs (root s)) ∧
        SpecialMove C C.isometryGroup (inducingSpace xs s T) P := by
  rw [inductionSet_eq hp h hs hb hn hc]
  exact eq_2_11_geometric h hs hz

theorem eq_2_11_translate (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (hb : HasColumns A (bad xs s))
    (hn : N ∈ hp.adapted.space.g) (hc : HasColumns N (goodBV xs s)) :
    DenseOrbit C T {S | ∃ X ∈ strict C P, S = hp.diagonal A N + X} ↔
      T ∈ C.g ∧ HasColumns T (bvFull xs (root s)) ∧
        SpecialMove C C.isometryGroup (inducingSpace xs s T) P := by
  have hu : hp.diagonal A N ∈ locus C P (goodBV xs s) (bad xs s) :=
    ⟨hp.diagonal_skew A hn,hp.diagonal_flag A hn hc hb⟩
  rw [← fibre_translate (hp.diagonal_skew A hn),← (geometric_fibre h hs hz hu).1]
  exact eq_2_11_geometric h hs hz

end Counting
end BMSZ
