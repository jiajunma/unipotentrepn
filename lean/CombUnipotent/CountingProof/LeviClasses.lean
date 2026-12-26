import CombUnipotent.CountingProof.LeviBranches

/-! # The relevance test for all branches of (2.11) using representatives -/

noncomputable section

namespace BMSZ.Counting
open Analysis (Kind)
open Module DualPart Orbit ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {s : Kind} {xs : DualPart} {M : Branch → Module.End ℂ V}

/-- A complete set of representatives. The two indices coincide on
classes away from the nonempty very even orthogonal case. -/
structure LeviClasses (C : ClassicalSpace V) (xs : DualPart) (s : Kind)
    (M : Branch → Module.End ℂ V) : Prop where
  skew : ∀ i, M i ∈ C.g
  shape : ∀ i, HasColumns (M i) (bvFull xs (root s))
  flags : FlagClasses C (nb xs s) (fun i ↦ inducingSpace xs s (M i))
  mark : Exceptional xs s → Isotropic C (inducingSpace xs s (M .I))
  full : ∀ T ∈ C.g, HasColumns T (bvFull xs (root s)) → ∃ i, SpecialOrbit C (M i) T
  same : SpecialOrbit C (M .I) (M .II) ↔ ¬ SplitFlag C (nb xs s)
  real : ∀ i, Relevant xs s C.gradingSignature i ↔
    ∃ P, Isotropic C P ∧ Levi.InducedAt C (M i) (goodBV xs s) (bad xs s) P

theorem levi_classes (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : Form xs s C.gradingSignature) : ∃ M, LeviClasses C xs s M := by
  obtain ⟨X,hx,hm,hp⟩ := prop_2_19_classes h hs hz
  choose M hM using fun i ↦ bv_over h hs hz (hx.null i) (hx.dim i)
  have ha (i) := (bv_maximal h hs hz).mp (hM i)
  have hc (i) := (ha i).2.1
  have ht (i) := (ha i).1
  have he (i) := (ha i).2.2
  have hf : (fun i ↦ inducingSpace xs s (M i)) = X := funext fun i ↦ (he i).symm
  refine ⟨M,ht,hc,by rwa [hf],by rwa [← he],?_,?_,?_⟩
  · intro T hu hk
    obtain ⟨i,hi⟩ := hx.full _ (Levi.null hu _) (inducing_dim h hk)
    exact ⟨i,(bv_special_iff h hs hz (ht i) (hc i) hu hk).mpr (by rwa [← he])⟩
  · rw [bv_special_iff h hs hz (ht .I) (hc .I) (ht .II) (hc .II),← he,← he]
    exact hx.same
  · intro i
    simp only [hp i,bv_induced h (ht i) (hc i),← he,Realized]
    exact ⟨fun ⟨P,hp,ha⟩ ↦ ⟨P,hp,ha.symm le_rfl⟩,fun ⟨P,hp,ha⟩ ↦ ⟨P,hp,ha.symm le_rfl⟩⟩

omit [FiniteDimensional ℂ V] in
theorem LeviClasses.prop_2_19_b (hm : LeviClasses C xs s M) (h : DualOrbit xs (root s))
    (hz : Form xs s C.gradingSignature) (i : Branch) :
    (∃ P, Isotropic C P ∧ Levi.InducedAt C (M i) (goodBV xs s) (bad xs s) P) ↔
      ((oddFree s ∧ nb xs s ≤ C.gradingSignature.1 ∧ nb xs s ≤ C.gradingSignature.2) ∨
        oddFree s = false) ∧ (Exceptional xs s → i = .I) :=
  (hm.real i).symm.trans (prop_2_19 h hz)

end BMSZ.Counting
