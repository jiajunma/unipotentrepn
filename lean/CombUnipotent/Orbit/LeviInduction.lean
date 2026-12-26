import CombUnipotent.Orbit.LeviQuotient

/-! # The simultaneous maximum of all ranks in a classical parabolic -/

noncomputable section

namespace BMSZ.Orbit.Levi
open Module LinearMap ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T S : Module.End ℂ V} {P Q : Submodule ℂ V}
  {xs bs : DualPart}

/-- A matrix over P attaining the greatest power ranks above the
two specified orbits of the full isometry and general linear groups. -/
def MaximalAt (C : ClassicalSpace V) (T : Module.End ℂ V) (xs bs : DualPart)
    (P : Submodule ℂ V) : Prop :=
  T ∈ C.g ∧ Flag C T xs bs P ∧
    ∀ S ∈ C.g, Flag C S xs bs P → ∀ i, powerRank S i ≤ powerRank T i

/-- A representative in the given complex special orbit attains the
simultaneous maximum over P. -/
def InducedAt (C : ClassicalSpace V) (T : Module.End ℂ V) (xs bs : DualPart)
    (P : Submodule ℂ V) : Prop :=
  ∃ S, SpecialOrbit C T S ∧ MaximalAt C S xs bs P

variable [FiniteDimensional ℂ V]

theorem maximal (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) :
    MaximalAt C T xs bs (space T (cut xs bs)) :=
  ⟨ht,flag ht hc hs hb,fun _ hu h i ↦ (h.raw_bound hu hs hb i).trans_eq (hc i).symm⟩

theorem over (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) (hp : C.Null P) (hd : finrank ℂ P = bs.sum) :
    ∃ S, HasColumns S (glRaw xs bs) ∧ MaximalAt C S xs bs P := by
  obtain ⟨f,hf,hm⟩ := (null ht (cut xs bs)).conjugate hp
    ((gl_columns hc hs hb).size.symm.trans hd.symm)
  have hi (x) : (f.conj T) (f x) = f (T x) := by
    change f (T (f.symm (f x))) = _
    rw [f.symm_apply_apply]
  rw [equivariant hi] at hm
  exact ⟨_,hc.conj f,hm ▸ maximal (skew_transport (f := f) ht hf) (hc.conj f) hs hb⟩

theorem maximal_iff (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) :
    MaximalAt C S xs bs P ↔ S ∈ C.g ∧ HasColumns S (glRaw xs bs) ∧ P = space S (cut xs bs) := by
  constructor
  · rintro ⟨hu,h,hmax⟩
    obtain ⟨U,hk,hv,hf,_⟩ := over ht hc hs hb h.null h.block.size.symm
    have hy : HasColumns S (glRaw xs bs) := fun i ↦
      le_antisymm (h.raw_bound hu hs hb i) ((hk i).symm.trans_le (hmax U hv hf i))
    exact ⟨hu,hy,h.unique hu hy hs hb⟩
  · rintro ⟨hu,hk,rfl⟩
    exact maximal hu hk hs hb

theorem induced_iff (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) :
    InducedAt C T xs bs P ↔ SpecialMove C C.isometryGroup (space T (cut xs bs)) P := by
  constructor
  · rintro ⟨S,⟨f,hf,he,hi⟩,h⟩
    rw [((maximal_iff ht hc hs hb).mp h).2.2]
    exact ⟨_,⟨f,hf,rfl,equivariant hi _⟩,he⟩
  · rintro ⟨a,⟨f,hf,he,hm⟩,hd⟩
    have h := conjugate_by C T hf (fun hε ↦ he.trans (hd hε))
    have hi (x) : (f.conj T) (f x) = f (T x) := by
      change f (T (f.symm (f x))) = _
      rw [f.symm_apply_apply]
    rw [equivariant hi] at hm
    exact ⟨_,h,hm ▸ maximal (h.skew ht) (hc.conj f) hs hb⟩

theorem real_unique (ht : T ∈ C.g) (hc : HasColumns T (glRaw xs bs))
    (hs : xs.SortedGE) (hb : bs.SortedGE) (hp : Isotropic C P) (hq : Isotropic C Q)
    (h : InducedAt C T xs bs P) (k : InducedAt C T xs bs Q) :
    SpecialMove C C.realGroup P Q :=
  (hp.real_iff_complex hq).mpr (((induced_iff ht hc hs hb).mp h).symm le_rfl |>.trans
    ((induced_iff ht hc hs hb).mp k))

end BMSZ.Orbit.Levi
