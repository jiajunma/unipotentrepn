import CombUnipotent.CountingProof.GeometricInduction
import CombUnipotent.Orbit.LeviFullClosure

/-! # The support variety of induction from a real parabolic in Counting §9.3 -/

noncomputable section
namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {s : Kind} {xs : DualPart}
  {T : Module.End ℂ V}

/-- The first branch in D* uses the orientation of a real isotropic
space. The full orthogonal group uses the entire Jordan stratum. -/
def realBranch (C : ClassicalSpace V) (xs : DualPart) (s : Kind) :=
  {Y : Module.End ℂ V | Y ∈ C.g ∧ HasColumns Y (bvFull xs (root s)) ∧
    (s = .Dstar → ∃ Q, Isotropic C Q ∧
      SpecialMove C C.isometryGroup (inducingSpace xs s Y) Q)}

def expectedVariety (C : ClassicalSpace V) (xs : DualPart) (s : Kind) :=
  @closure _ (Zariski.topology (Module.End ℂ V)) (realBranch C xs s)

/-- Saturate with the group of the chosen real form. This takes
arbitrary orbit shapes on the two Levi factors as arguments. -/
def inducedVariety (C : ClassicalSpace V) (s : Kind) (P : Submodule ℂ V)
    (rs bs : DualPart) :=
  if s = .Dstar then saturatedClosure C (locus C P rs bs)
  else fullClosure C (locus C P rs bs)

omit [FiniteDimensional ℂ V] in
theorem realBranch_full (C : ClassicalSpace V) (xs : DualPart) (hs : s ≠ .Dstar) :
    realBranch C xs s = shape C (bvFull xs (root s)) := by
  ext Y
  simp [realBranch,shape,hs]

theorem realBranch_star (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (he : s = .Dstar)
    (hp : Isotropic C P) (hd : finrank ℂ P = nb xs s)
    (ht : MaximalAt C T (goodBV xs s) (bad xs s) P) :
    realBranch C xs s = {Y | SpecialOrbit C T Y} := by
  obtain ⟨hu,hc,hf⟩ := (bv_maximal h hs hz).mp ht
  have hneg : C.d = -1 := by simpa [he,oddFree] using hs.dot
  ext Y
  constructor
  · rintro ⟨hy,hk,hm⟩
    obtain ⟨Q,hq,hq'⟩ := hm he
    have hl : finrank ℂ Q = finrank ℂ P := by
      obtain ⟨a,ha,_⟩ := hq'
      exact ha.dim.symm.trans ((inducing_dim h hk).trans hd.symm)
    have hv : SpecialMove C C.isometryGroup Q P :=
      ⟨1,(hq.connected_compact hp hneg hl).mono (show C.compactGroup ≤ C.isometryGroup from
        fun _ hx ↦ hx.1.1),fun _ ↦ rfl⟩
    apply (bv_special_iff h hs hz hu hc hy hk).mpr
    rw [← hf]
    exact (hq'.trans hv).symm le_rfl
  · intro ho
    change SpecialOrbit C T Y at ho
    refine ⟨ho.skew hu,ho.columns hc,fun _ ↦ ⟨P,hp,?_⟩⟩
    rw [hf]
    exact (bv_special_iff h hs hz (ho.skew hu) (ho.columns hc) hu hc).mp ho.symm

/-- Agreement with the labels of (8.4) without choosing a preferred
matrix representative in the definition of the support. -/
theorem LeviClasses.first_stratum {M : Branch → Module.End ℂ V}
    (hm : LeviClasses C xs s M) (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (he : s = .Dstar) :
    realBranch C xs s = {Y | SpecialOrbit C (M .I) Y} := by
  have hfit := fits_balanced h hz (by rw [he]; rfl)
  obtain ⟨P,hp,T,ho,ht⟩ := (hm.real .I).mp ⟨hfit,fun _ ↦ rfl⟩
  obtain ⟨_,hc,hp'⟩ := (bv_maximal h hs hz).mp ht
  have hd : finrank ℂ P = nb xs s := by rw [hp']; exact inducing_dim h hc
  rw [realBranch_star h hs hz he hp hd ht]
  exact Set.ext (fun _ ↦ ⟨fun hy ↦ ho.trans hy,fun hy ↦ ho.symm.trans hy⟩)

theorem induction_variety (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) (hp : Isotropic C P)
    (hd : finrank ℂ P = nb xs s) :
    inducedVariety C s P (goodBV xs s) (bad xs s) = expectedVariety C xs s := by
  obtain ⟨T,ht⟩ := bv_over h hs hz hp.null hd
  have hg : DenseOrbit C T (locus C P (goodBV xs s) (bad xs s)) :=
    (geometric_induction h hs hz).mpr ⟨T,SpecialOrbit.refl _ _,ht⟩
  obtain ⟨hu,hc,_⟩ := (bv_maximal h hs hz).mp ht
  unfold inducedVariety expectedVariety
  split
  · rename_i he
    rw [realBranch_star h hs hz he hp hd ht]
    exact hg.saturated
  · rename_i he
    rw [realBranch_full C xs he]
    exact hg.full hu hc

end BMSZ.Counting
