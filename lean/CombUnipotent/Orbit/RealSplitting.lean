import CombUnipotent.Orbit.RealHalfFlag

/-! # The two real special orthogonal orbits for an even-row shape -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace HalfFlag SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T S : Module.End ℂ V} {xs : DualPart}

theorem EvenRows.balanced (h : EvenRows xs) (hd : C.d = 1)
    (ht : RealElement C T) (hc : HasColumns T xs) (i : ℕ) :
    (ht.pair i).1 = (ht.pair i).2 := by
  rcases Nat.even_or_odd i with ⟨j,rfl⟩|hi
  · have he := h j
    rw [hc.height,hc.height,two_mul] at he
    have := ht.pair_size (j+j)
    omega
  · exact ht.balanced (by rw [hd,one_mul,hi.neg_one_pow])

theorem EvenRows.real_iff_complex (h : EvenRows xs) (hd : C.d = 1)
    (ht : RealElement C T) (hc : HasColumns T xs)
    (hu : RealElement C S) (hk : HasColumns S xs) :
    RealSpecial C T S ↔ SpecialOrbit C T S := by
  rw [special_classes ht hc hu hk,and_iff_right_iff_imp]
  intro _
  apply point_eq.mpr
  intro i
  rw [ht.read_value hc.kill,hu.read_value hk.kill]
  have ht' := ht.pair_size i
  have hu' := hu.pair_size i
  rw [← hc.height,← hc.height] at ht'
  rw [← hk.height,← hk.height] at hu'
  have := h.balanced hd ht hc i
  have := h.balanced hd hu hk i
  exact Prod.ext (by omega) (by omega)

/-- In positive dimension there are exactly two real SO orbits of
this shape whenever a real matrix exists. Both are in the same
full O orbit. The second representative is a real reflection of T. -/
theorem EvenRows.two_real (h : EvenRows xs) (he : C.ε = 1) (hd : C.d = 1)
    (hn : 0 < finrank ℂ V) (ht : RealElement C T) (hc : HasColumns T xs) :
    ∃ S, RealElement C S ∧ HasColumns S xs ∧
      (∃ f ∈ C.realGroup, LinearMap.det f.toLinearMap = -1 ∧ ∀ x, S (f x) = f (T x)) ∧
      ∀ U, RealElement C U → HasColumns U xs → (RealSpecial C T U ↔ ¬ RealSpecial C S U) := by
  obtain ⟨f,hf,hm,_⟩ := (Isotropic.bot C).opposite_det he hd (by simp [hn])
  have hi := Conjugate.of_preserves (C := C) (D := C) (e := f) ⟨rfl,rfl,hf.1,hf.2⟩ T
  have hs := hi.realElement ht
  obtain ⟨_,ho,hb⟩ := h.doubled hc
  have hp : SplitFlag C (finrank ℂ (space T)) :=
    ⟨he,by have := dim_half hb ho; omega,dim_half hb ho⟩
  have hg : FlagMove C.isometryGroup (space T) (space (f.conj T)) (-1) :=
    ⟨f,hf.1,hm,equivariant hi.act⟩
  refine ⟨_,hs,hc.conj f,⟨f,hf,hm,hi.act⟩,fun U hu hk ↦ ?_⟩
  have hu' := (Jordan.similar_iff hb).mp ((Jordan.similar_iff hc).mpr hk)
  rw [h.real_iff_complex hd ht hc hu hk,h.real_iff_complex hd hs (hc.conj f) hu hk,
    very_even_special ht.skew hu.skew hb ho,very_even_special hs.skew hu.skew (hb.conj f) ho,
    and_iff_right hu',and_iff_right hu']
  exact hp.two ht.half.null hg hu.half.null ((dim_space hb ho).trans (dim_space hu' ho).symm)

end BMSZ.Orbit
