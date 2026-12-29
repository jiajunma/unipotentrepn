import CombUnipotent.Orbit.MaximalIsotropic
import CombUnipotent.Theory.SiegelSeedReal

/-! # Split signatures in JAMS 6.6 and the two Siegel coordinates -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open Orbit Orbit.Isotropic Analysis Analysis.RootDensity Analysis.Polar.Lie Module
open Analysis.SectionTen.InductionStep

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {P Q : Submodule ℂ V} {t : Signature}

/-- Existence of the decomposition from Definition 6.6. The opposite is
fixed by the given Cartan operator. -/
def Split (C : ClassicalSpace V) : Prop :=
  ∃ X, Maximal (Isotropic C) X ∧ IsCompl X (opposite C X)

theorem matched_row (h : Matched C t) : RowType C t.kind 0 := by
  constructor <;> simp only [h.d,h.eps,pow_zero,mul_one]
  · cases e : t.kind <;> norm_num [grading,e,oddFree]
  · cases e : t.kind <;> norm_num [grading,sign,Analysis.Polar.Lie.diagonal,e,quaternionic]

theorem Frame.isotropic (D : Frame C) : Isotropic C D.X := ⟨D.stable,D.null⟩

variable [FiniteDimensional ℂ V]

theorem Frame.maximal (D : Frame C) : Maximal (Isotropic C) D.X :=
  D.isotropic.maximal_of_complement D.split

/-- Passage between the plane used for the principal series and the actual
subspace, preserving X as well as L(X). -/
def frameEquiv (C : ClassicalSpace V) :
    Frame C ≃ {X // Maximal (Isotropic C) X ∧ IsCompl X (opposite C X)} where
  toFun D := ⟨D.X,D.maximal,D.split⟩
  invFun X := ⟨X.val,X.prop.1.1.real,X.prop.1.1.null,X.prop.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_iff_frame : Split C ↔ Nonempty (Frame C) := by
  constructor
  · rintro ⟨X,h⟩
    exact ⟨(frameEquiv C).symm ⟨X,h⟩⟩
  · rintro ⟨D⟩
    exact ⟨D.X,D.maximal,D.split⟩

theorem maximal_rank (h : Matched C t) (hx : Maximal (Isotropic C) P) :
    finrank ℂ P = t.copies * t.rank := by
  rw [((maximal_iff (matched_row h)).mp hx).2,h.signature]
  have hv := t.valid
  cases e : t.kind <;> simp [Signature.copies,Signature.rank,limit,quaternionic,Valid,e] at hv ⊢ <;>
    omega

theorem residual_rank (h : Matched C t) (hx : Maximal (Isotropic C) P) :
    finrank ℂ (middle C P) = t.zeroWeights := by
  have hd := hx.1.dimension
  rw [maximal_rank h hx,← C.gradingSignature_sum,h.signature] at hd
  simp only [Signature.zeroWeights,Signature.dim,mul_assoc]
  omega

theorem complement_iff (h : Matched C t) (hx : Maximal (Isotropic C) P) :
    IsCompl P (P.map C.L) ↔ t.zeroWeights = 0 := by
  rw [← residual_rank h hx,Submodule.finrank_eq_zero]
  exact hx.1.complement_iff_no_middle

theorem split_iff_no_zero_weights (h : Matched C t) : Split C ↔ t.zeroWeights = 0 := by
  constructor
  · rintro ⟨P,hp,he⟩
    exact (complement_iff h hp).mp he
  · intro hz
    obtain ⟨P,hp⟩ := exists_maximal (matched_row h)
    exact ⟨P,hp,(complement_iff h hp).mpr hz⟩

theorem split_at (h : Matched C t) (hx : Maximal (Isotropic C) P) :
    Split C ↔ IsCompl P (P.map C.L) :=
  (split_iff_no_zero_weights h).trans (complement_iff h hx).symm

theorem split_iff_grades (h : Matched C t) :
    Split C ↔ t.p = t.q ∧ (quaternionic t.kind → t.p % 2 = 0) := by
  obtain ⟨P,hp⟩ := exists_maximal (matched_row h)
  have he := complement_iff_signature (matched_row h) hp
  rw [h.signature] at he
  exact (split_at h hp).trans he

/-- Type C* uses complex grades twice the quaternionic indices.
Type D* has grades (n,n) and splits precisely when n is even. -/
theorem definition_6_6 (h : Matched C t) :
    Split C ↔ match t.kind with
      | .B => False
      | .D | .Cstar => t.p = t.q
      | .C | .M => True
      | .Dstar => t.p % 2 = 0 := by
  rw [split_iff_grades h]
  have hv := t.valid
  cases e : t.kind <;> simp [e,Valid,quaternionic] at hv ⊢ <;> omega

/-- Conjugacy of both subspaces by a single element of K on the specified
cover. The result holds even when their sum is proper. -/
theorem compact_conjugate {R : ClassicalGroup} {X Y : Submodule ℂ R.V}
    (hx : Maximal (Isotropic R.space) X) (hy : Maximal (Isotropic R.space) Y) :
    ∃ k : R.native.K, X.map (rep R k.val).val.toLinearMap = Y ∧
      (X.map R.space.L).map (rep R k.val).val.toLinearMap = Y.map R.space.L := by
  obtain ⟨f,hf,hp,hq⟩ := maximal_transitive (matched_row R.native.matched) hx hy
  obtain ⟨g,hg⟩ := R.onto ⟨f,hf.1⟩
  have he : (rep R g).val = f := congrArg Subtype.val hg
  have hk : g ∈ R.native.K := by
    change (rep R g).val ∈ R.space.compactGroup
    rwa [he]
  exact ⟨⟨g,hk⟩,by change X.map (rep R g).val.toLinearMap = _; rwa [he],
    by change (X.map R.space.L).map (rep R g).val.toLinearMap = _; rw [he]; exact hq⟩

end BMSZ.Theory.SiegelSeed
