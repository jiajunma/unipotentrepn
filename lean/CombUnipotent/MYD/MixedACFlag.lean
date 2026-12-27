import CombUnipotent.CountingProof.Levi
import CombUnipotent.CountingProof.Isotropic
import CombUnipotent.Orbit.LeviMiddle
import CombUnipotent.Orbit.RealClasses
import CombUnipotent.CountingProof.QuaternionicFixed

/-!
# Reading the residual signed orbit in a mixed BV orbit

This is a statement about real matrices and arbitrary inducing flags. It does not
require the bound on κ in Construction (9.34) or a trivial GL nilpotent orbit.
-/

noncomputable section

namespace BMSZ.Construction.MixedAC
open Module DualPart Orbit Counting Orbit.SYD
open Analysis (Kind)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T : Module.End ℂ V}
  {xs : DualPart} {s : Kind} {z : Signs}

/-- Reality descends to the quotient in the Witt coordinates of a real flag. -/
theorem mid_real (hp : Isotropic C P) (ht : RealElement C T)
    (hi : ∀ x ∈ P, T x ∈ P) :
    RealElement hp.adapted.space (hp.mid ht.skew hi) := by
  refine ⟨hp.mid_skew ht.skew hi,?_⟩
  intro x
  apply Subtype.ext
  rw [← sub_eq_zero]
  apply Submodule.disjoint_def.mp hp.middle_disjoint
  · have ha := hp.real _ (hp.mid_mod ht.skew hi x)
    rw [map_sub,ht.real] at ha
    have hb := hp.mid_mod ht.skew hi (hp.adapted.space.J x)
    change T (C.J x) - _ ∈ P at hb
    have hc := P.sub_mem hb ha
    rw [sub_sub_sub_cancel_left] at hc
    exact hc
  · exact (Isotropic.middle C P).sub_mem (Subtype.property _) (Subtype.property _)

/-- The label of the nilpotent endomorphism on P-perp/P. -/
def middleCycle (hp : Isotropic C P) (ht : RealElement C T)
    (hi : ∀ x ∈ P, T x ∈ P) (l : ℕ) : Cycle :=
  basis ((mid_real hp ht hi).read l)

abbrev Matrices (C : ClassicalSpace V) (xs : DualPart) (s : Kind) :=
  RealMatrices C (bvFull xs (root s))

/-- Any flag exhibiting the GL and residual Jordan types can be used. -/
def FromResidual (xs : DualPart) (s : Kind) (T : Matrices C xs s) (u : Cycle) : Prop :=
  ∃ (P : Submodule ℂ V) (hp : Isotropic C P)
    (hf : Levi.Flag C T.val (goodBV xs s) (bad xs s) P),
    middleCycle hp T.prop.1 hf.invariant (goodBV xs s).length = u

/-- The expression obtained by using the canonical flag directly. -/
def recover (h : DualOrbit xs (root s)) (T : Matrices C xs s) : Cycle :=
  let he := eq_2_11_real h T.prop.1 T.prop.2
  middleCycle he.1 T.prop.1 he.2.2.1.invariant (goodBV xs s).length

theorem fromResidual_iff (h : DualOrbit xs (root s)) (T : Matrices C xs s) (u : Cycle) :
    FromResidual xs s T u ↔ recover h T = u := by
  have he := eq_2_11_real h T.prop.1 T.prop.2
  constructor
  · rintro ⟨P,hp,hf,rfl⟩
    have hp' : P = inducingSpace xs s T.val :=
      (Levi.flag_iff T.prop.1.skew ((bv_raw h).mp T.prop.2)
        (bvCols_spec h.good).sorted h.gl_sorted).mp hf
    subst P
    rfl
  · rintro rfl
    exact ⟨_,he.1,he.2.2.1,rfl⟩

theorem recover_mem (h : DualOrbit xs (root s)) (hs : RowType C s 0)
    (hz : C.gradingSignature = z) (T : Matrices C xs s) :
    recover h T ∈ Quaternionic.Fibre s (goodBV xs s) (reduced xs s z) := by
  have he := eq_2_11_real h T.prop.1 T.prop.2
  have hf := he.2.2.1
  have hc := he.1.mid_columns T.prop.1.skew hf
  have hr := mid_real he.1 T.prop.1 hf.invariant
  obtain ⟨ht,hh,hsg,_⟩ := hr.diagram_spec (he.1.adapted.row hs) hc.kill
  exact ⟨_,ht,hh.unique hc,hsg.trans (middle_signature hz he.1 (inducing_dim h T.prop.2)),rfl⟩

theorem disjoint (h : DualOrbit xs (root s)) {u v : Cycle} (hu : u ≠ v) :
    Disjoint {T : Matrices C xs s | FromResidual xs s T u}
      {T : Matrices C xs s | FromResidual xs s T v} := by
  intro _ ha hb T ht
  exact hu (((fromResidual_iff h T u).mp (ha ht)).symm.trans
    ((fromResidual_iff h T v).mp (hb ht)))

end BMSZ.Construction.MixedAC
