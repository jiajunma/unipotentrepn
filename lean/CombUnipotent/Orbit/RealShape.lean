import CombUnipotent.Orbit.SignatureRange
import CombUnipotent.Orbit.ClassCycles

/-! # A numerical real-point criterion for any classical nilpotent shape -/

noncomputable section

namespace BMSZ.Orbit
open Module Analysis SYD ClassicalSpace HalfFlag

variable {s : Kind} {xs : DualPart} {z : Signs}

theorem signature_exists_iff (hp : Partition (orthogonal s) xs)
    (hz : RowOK s z) (ht : z.1 + z.2 = xs.sum) :
    (∃ E, Typed s E ∧ cols E = xs ∧ sig E = z) ↔
      eqPair (halfArea xs) ≤ z ∧ (quaternionic s → ∀ x ∈ xs, x % 2 = 0) := by
  constructor
  · rintro ⟨E,h,rfl,rfl⟩
    exact ⟨halfArea_le E,h.even_columns⟩
  rintro ⟨hl,hq⟩
  obtain ⟨E,h,rfl⟩ := hp.typed hq
  cases ho : oddFree s
  · have := h.balanced ho
    have := sig_total E
    simp only [RowOK,ho,Bool.false_eq_true,ite_false] at hz
    exact ⟨E,h,rfl,Prod.ext (by omega) (by omega)⟩
  · exact h.reassign ho hz ht hl

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V}

/-- For C* and D* the signature and dimension refer to complex
dimensions. All column heights must then be even. -/
theorem real_shape_iff (hs : RowType C s 0) (xs : DualPart) :
    (∃ T, RealElement C T ∧ HasColumns T xs) ↔
      Partition (orthogonal s) xs ∧ xs.sum = finrank ℂ V ∧
      eqPair (halfArea xs) ≤ C.gradingSignature ∧
      (quaternionic s → ∀ x ∈ xs, x % 2 = 0) := by
  constructor
  · rintro ⟨T,h,hc⟩
    have hp := hc.partition h.skew hs.sign
    exact ⟨hp,hc.size,(signature_exists_iff hp hs.allowed
      (C.gradingSignature_sum.trans hc.size.symm)).mp
      ⟨_,h.read_typed hs _,h.read_shape hc,h.read_signature hc.kill⟩⟩
  rintro ⟨hp,hd,he⟩
  obtain ⟨E,h,rfl,hz⟩ := (signature_exists_iff hp hs.allowed
    (C.gradingSignature_sum.trans hd.symm)).mpr he
  obtain ⟨T,ht,hc,_⟩ := h.matrix hs hz
  exact ⟨T,ht,hc⟩

/-- The only further test for a specified complex orbit is the
component of the half-dimensional flag in even-row type D. -/
theorem real_special_point_iff (hs : RowType C s 0) (ht : T ∈ C.g) (hc : HasColumns T xs) :
    (∃ S, RealElement C S ∧ SpecialOrbit C T S) ↔
      eqPair (halfArea xs) ≤ C.gradingSignature ∧
      (quaternionic s → ∀ x ∈ xs, x % 2 = 0) ∧
      (C.ε = 1 → EvenRows xs → Realized C (space T)) := by
  constructor
  · rintro ⟨S,h,hk⟩
    have hq := ((real_shape_iff hs xs).mp ⟨S,h,hk.columns hc⟩).2.2
    exact ⟨hq.1,hq.2,fun _ _ ↦ ⟨_,h.half,hk.space.symm le_rfl⟩⟩
  rintro ⟨hz,hq,hf⟩
  obtain ⟨S,h,hk⟩ := (real_shape_iff hs xs).mpr ⟨hc.partition ht hs.sign,hc.size,hz,hq⟩
  by_cases he : C.ε = 1
  · by_cases hr : EvenRows xs
    · obtain ⟨_,ho,hb⟩ := hr.doubled hc
      have hk' := (Jordan.similar_iff hb).mp ((Jordan.similar_iff hc).mpr hk)
      exact (real_matrix_iff ht hb ho h hk').mpr (hf he hr)
    exact ⟨S,h,(special_of_odd ht h.skew hc hr).mpr hk⟩
  obtain ⟨f,hf',hi⟩ := (nilpotent_isometry rfl ht h.skew hc).mpr hk
  exact ⟨S,h,f,hf',fun he' ↦ (he he').elim,hi⟩

end BMSZ.Orbit
