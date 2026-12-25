import CombUnipotent.Orbit.NilpotentOrbit
import CombUnipotent.Orbit.RealComponents

/-! # Induction with no residual block, including the two SO orbits -/

noncomputable section

namespace BMSZ.Orbit.HalfFlag
open Module LinearMap ClassicalSpace Jordan

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T S : Module.End ℂ V} {xs : DualPart} {P Q : Submodule ℂ V}

/-- A representative of the special orbit lies over this parabolic,
with the given type on its general linear block. -/
def InductionAt (C : ClassicalSpace V) (T : Module.End ℂ V) (xs : DualPart)
    (P : Submodule ℂ V) : Prop :=
  ∃ S, SpecialOrbit C T S ∧ Inducing C S xs P

variable [FiniteDimensional ℂ V]

theorem orbit_iff (ht : T ∈ C.g) (hc : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE) :
    InductionAt C T xs P ↔ SpecialMove C C.isometryGroup (space T) P := by
  constructor
  · rintro ⟨S,h,hp⟩
    rw [(inducing_iff (h.skew ht) (h.columns hc) hs).mp hp]
    exact h.space
  · rintro ⟨a,⟨f,hf,ha,hp⟩,hd⟩
    have h := conjugate_by C T hf (fun he ↦ ha.trans (hd he))
    refine ⟨_,h,(inducing_iff (h.skew ht) (h.columns hc) hs).mpr (hp.symm.trans ?_)⟩
    apply equivariant (f := f)
    intro x
    change f (T (f.symm (f x))) = _
    rw [f.symm_apply_apply]

theorem real_iff (ht : T ∈ C.g) (hc : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE) :
    (∃ P, Isotropic C P ∧ InductionAt C T xs P) ↔ Realized C (space T) := by
  simp only [orbit_iff ht hc hs,Realized]
  exact ⟨fun ⟨P,hp,h⟩ ↦ ⟨P,hp,h.symm le_rfl⟩,fun ⟨P,hp,h⟩ ↦ ⟨P,hp,h.symm le_rfl⟩⟩

theorem same_iff (ht : T ∈ C.g) (hu : S ∈ C.g) (hc : HasColumns T (glRaw [] xs))
    (hk : HasColumns S (glRaw [] xs)) (hs : xs.SortedGE) :
    SpecialOrbit C T S ↔ ∃ P, InductionAt C T xs P ∧ InductionAt C S xs P := by
  rw [very_even_special ht hu hc hs,and_iff_right hk]
  simp only [orbit_iff ht hc hs,orbit_iff hu hk hs]
  exact ⟨fun h ↦ ⟨_,h,1,.id _ _,fun _ ↦ rfl⟩,
    fun ⟨_,h,g⟩ ↦ h.trans (g.symm le_rfl)⟩

/-- Moving one matrix by the full orthogonal group realizes each flag.
The determinant of the mover is unrestricted here. -/
theorem over_flag (ht : T ∈ C.g) (hc : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE)
    (hp : C.Null P) (hd : finrank ℂ P = xs.sum) :
    ∃ S ∈ C.g, HasColumns S (glRaw [] xs) ∧ space S = P := by
  obtain ⟨f,hf,hp'⟩ := (null ht).conjugate hp ((dim_space hc hs).trans hd.symm)
  have he : ∀ x, (f.conj T) (f x) = f (T x) := by
    intro x
    change f (T (f.symm (f x))) = _
    rw [f.symm_apply_apply]
  refine ⟨f.conj T,?_,(similar_iff hc).mp ⟨f,he⟩,(equivariant he).symm.trans hp'⟩
  intro x y
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  rw [he,he,hf,hf]
  exact ht x y

/-- There are precisely two special orbits. The second matrix exists
even if the other component of the flag variety has no real point. -/
theorem two_orbits (ht : T ∈ C.g) (hc : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE)
    (hd : SplitFlag C xs.sum) :
    ∃ S ∈ C.g, HasColumns S (glRaw [] xs) ∧
      ∀ U ∈ C.g, HasColumns U (glRaw [] xs) →
      (SpecialOrbit C T U ↔ ¬ SpecialOrbit C S U) := by
  rw [← dim_space hc hs] at hd
  obtain ⟨P,hp,hq⟩ := hd.alternative (null ht)
  obtain ⟨S,hu,hk,rfl⟩ := over_flag ht hc hs hp (hq.dim.symm.trans (dim_space hc hs))
  refine ⟨S,hu,hk,fun U hv hl ↦ ?_⟩
  rw [very_even_special ht hv hc hs,very_even_special hu hv hk hs,and_iff_right hl,
    and_iff_right hl]
  exact hd.two (null ht) hq (null hv) ((dim_space hc hs).trans (dim_space hl hs).symm)

end BMSZ.Orbit.HalfFlag
