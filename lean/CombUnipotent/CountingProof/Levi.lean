import CombUnipotent.CountingProof.RealBranches
import CombUnipotent.Orbit.LeviInduction

/-! # Counting (2.11) for power ranks and actual matrices on all six real forms -/

noncomputable section

namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {P Q : Submodule ℂ V} {s : Kind} {xs : DualPart}
  {T S : Module.End ℂ V}

def goodBV (xs : DualPart) (s : Kind) := bvCols (good xs s) (root s)

def inducingSpace (xs : DualPart) (s : Kind) (T : Module.End ℂ V) :=
  Levi.space T (Levi.cut (goodBV xs s) (bad xs s))

variable [FiniteDimensional ℂ V]

theorem bv_raw (h : DualOrbit xs (root s)) :
    HasColumns T (bvFull xs (root s)) ↔ HasColumns T (glRaw (goodBV xs s) (bad xs s)) := by
  constructor
  · intro hc
    exact HalfFlag.of_height hc.nilpotent (fun i ↦ (h.bv_columns i).symm.trans (hc.height i))
  · intro hc
    exact HalfFlag.of_height hc.nilpotent (fun i ↦ (h.bv_columns i).trans (hc.height i))

theorem inducing_dim (h : DualOrbit xs (root s)) (hc : HasColumns T (bvFull xs (root s))) :
    finrank ℂ (inducingSpace xs s T) = nb xs s :=
  (Levi.gl_columns ((bv_raw h).mp hc) (bvCols_spec h.good).sorted h.gl_sorted).size.symm

theorem eq_2_11 (h : DualOrbit xs (root s)) (ht : T ∈ C.g)
    (hc : HasColumns T (bvFull xs (root s))) :
    ∃! P : Submodule ℂ V, C.Null P ∧ ∃ hp : ∀ x ∈ P, T x ∈ P,
      HasColumns (T.restrict hp) (bad xs s) ∧
      HasColumns (Levi.quotientEnd hp (Levi.stable_perp ht hp)) (goodBV xs s) := by
  simp_rw [← Levi.blocks_iff ht]
  exact Levi.unique_flag ht ((bv_raw h).mp hc) (bvCols_spec h.good).sorted h.gl_sorted

theorem eq_2_11_real (h : DualOrbit xs (root s)) (ht : RealElement C T)
    (hc : HasColumns T (bvFull xs (root s))) :
    Isotropic C (inducingSpace xs s T) ∧
    Levi.MaximalAt C T (goodBV xs s) (bad xs s) (inducingSpace xs s T) :=
  ⟨Levi.isotropic ht _,Levi.maximal ht.skew ((bv_raw h).mp hc)
    (bvCols_spec h.good).sorted h.gl_sorted⟩

theorem bv_maximal (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) :
    Levi.MaximalAt C T (goodBV xs s) (bad xs s) P ↔
      T ∈ C.g ∧ HasColumns T (bvFull xs (root s)) ∧ P = inducingSpace xs s T := by
  obtain ⟨S,hu,hk⟩ := bv_matrix h hs hz
  rw [Levi.maximal_iff hu ((bv_raw h).mp hk) (bvCols_spec h.good).sorted h.gl_sorted,bv_raw h]
  rfl

theorem bv_over (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (hp : C.Null P) (hd : finrank ℂ P = nb xs s) :
    ∃ T, Levi.MaximalAt C T (goodBV xs s) (bad xs s) P := by
  obtain ⟨S,hu,hk⟩ := bv_matrix h hs hz
  obtain ⟨T,_,ht⟩ := Levi.over hu ((bv_raw h).mp hk) (bvCols_spec h.good).sorted h.gl_sorted hp hd
  exact ⟨T,ht⟩

theorem bv_induced (h : DualOrbit xs (root s)) (ht : T ∈ C.g)
    (hc : HasColumns T (bvFull xs (root s))) :
    Levi.InducedAt C T (goodBV xs s) (bad xs s) P ↔
      SpecialMove C C.isometryGroup (inducingSpace xs s T) P :=
  Levi.induced_iff ht ((bv_raw h).mp hc) (bvCols_spec h.good).sorted h.gl_sorted

theorem prop_2_19_a (h : DualOrbit xs (root s)) (ht : T ∈ C.g)
    (hc : HasColumns T (bvFull xs (root s))) (hp : Isotropic C P) (hq : Isotropic C Q)
    (ha : Levi.InducedAt C T (goodBV xs s) (bad xs s) P)
    (hb : Levi.InducedAt C T (goodBV xs s) (bad xs s) Q) : SpecialMove C C.realGroup P Q :=
  Levi.real_unique ht ((bv_raw h).mp hc) (bvCols_spec h.good).sorted h.gl_sorted hp hq ha hb

end BMSZ.Counting
