import CombUnipotent.Orbit.RealShape

/-! # Matching real points of the matrix and flag varieties in type D -/

noncomputable section

namespace BMSZ.Orbit
open Module Analysis ClassicalSpace HalfFlag

theorem EvenRows.even_columns {xs : DualPart} (h : EvenRows xs) (hp : Parity true xs) :
    ∀ x ∈ xs, x % 2 = 0 := by
  match xs with
  | [] => simp
  | [x] =>
    have hx : x = 0 := h 0
    simp [hx]
  | x :: y :: xs =>
    have he : x = y := h 0
    have ht : EvenRows xs := by
      intro i
      have := h (i+1)
      rw [Nat.mul_succ,show 2*i+2+1 = (2*i+1)+2 by omega] at this
      exact this
    have hu := ((parity_cons _ _ _).mp hp).1
    obtain ⟨hv,hw⟩ := (parity_cons false y xs).mp hu
    have hi := ht.even_columns hv
    have hk : first xs % 2 = 0 := by
      cases xs with
      | nil => rfl
      | cons a xs => exact hi a (by simp)
    have hy := (hw rfl).trans hk
    simp only [List.forall_mem_cons]
    exact ⟨he.symm ▸ hy,hy,hi⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {s : Kind} {P : Submodule ℂ V}

theorem EvenRows.real_point_iff (h : EvenRows xs) (hs : RowType C s 0) (he : C.ε = 1)
    (ht : T ∈ C.g) (hc : HasColumns T xs) :
    (∃ S, RealElement C S ∧ SpecialOrbit C T S) ↔ Realized C (space T) := by
  rw [real_special_point_iff hs ht hc]
  refine ⟨fun h₀ ↦ h₀.2.2 he h,fun hp ↦ ⟨?_,fun _ ↦ ?_,fun _ _ ↦ hp⟩⟩
  · obtain ⟨_,ho,hb⟩ := h.doubled hc
    obtain ⟨Q,hq,hd⟩ := hp.dim
    have hf : halfArea xs = finrank ℂ Q := by
      have := h.halfArea_eq
      have := dim_half hb ho
      have := hc.size
      omega
    rw [hf,hq.signature]
    exact ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩
  · exact h.even_columns (hc.partition ht (o := true) he).parity

theorem HalfFlag.doubled_even (ho : xs.SortedGE) : EvenRows (glRaw [] xs) := fun i ↦
  (repeated ho i (j := 0) (by decide)).trans (repeated ho i (j := 1) le_rfl).symm

/-- Relevance is exactly existence of a real point in this special orbit. -/
theorem HalfFlag.real_doubled_iff (hs : RowType C s 0) (he : C.ε = 1)
    (ht : T ∈ C.g) (hc : HasColumns T (glRaw [] xs)) (ho : xs.SortedGE) :
    (∃ S, RealElement C S ∧ SpecialOrbit C T S) ↔
      ∃ P, Isotropic C P ∧ InductionAt C T xs P :=
  ((doubled_even ho).real_point_iff hs he ht hc).trans (real_iff ht hc ho).symm

/-- The real matrix can be chosen over the original real flag. -/
theorem HalfFlag.real_at (hs : RowType C s 0) (he : C.ε = 1)
    (ht : T ∈ C.g) (hc : HasColumns T (glRaw [] xs)) (ho : xs.SortedGE) (hp : Isotropic C P) :
    InductionAt C T xs P ↔ ∃ S, RealElement C S ∧ SpecialOrbit C T S ∧ Inducing C S xs P := by
  refine ⟨fun h ↦ ?_,fun ⟨S,_,h,hp⟩ ↦ ⟨S,h,hp⟩⟩
  obtain ⟨S,hu,hk⟩ := (real_doubled_iff hs he ht hc ho).mpr ⟨P,hp,h⟩
  have hf := (orbit_iff ht hc ho).mp h
  obtain ⟨U,hv,hl,hq⟩ := real_over_flag hu (hk.columns hc) hp (by
    obtain ⟨_,hd,_⟩ := hf
    exact (dim_space (hk.columns hc) ho).trans ((dim_space hc ho).symm.trans hd.dim))
  exact ⟨U,hv,(very_even_special ht hv.skew hc ho).mpr ⟨hl,by rwa [hq]⟩,
    (inducing_iff hv.skew hl ho).mpr hq.symm⟩

end BMSZ.Orbit
