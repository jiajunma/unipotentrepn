import CombUnipotent.Moment.HeadIso

/-! # Necessity of every row-type rule in Definition 9.1 for the complex minus space -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Signed
open ClassicalSpace SYD

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open Analysis

variable {C : ClassicalSpace V} {T : Module.End ℂ V} {s : Kind} {n : ℕ}
  [FiniteDimensional ℂ V]

theorem row_type (ht : T ∈ C.p) (hs : RowType C s n) : RowOK s (pair C T n) := by
  obtain ⟨P,h⟩ := heads C ht n
  rw [← h.dimensions]
  have hd := hs.dot
  unfold RowOK
  split
  · rename_i ho
    intro hq
    rw [ite_eq_left ho] at hd
    have he : C.ε * (-1)^n = -1 := by
      calc
        _ = C.ε * C.d * (C.d * (-1)^n) := by
          rw [← mul_assoc _ C.d,mul_assoc C.ε,C.d_sq,mul_one]
        _ = -1 := by rw [hd,hs.square,ite_eq_left hq,mul_one]
    exact ⟨h.space.even hd he (one_mul _),h.space.even hd he (by simp)⟩
  · rename_i ho
    exact h.space.balance (by rwa [ite_eq_right ho] at hd)

theorem typed_of_rows (ht : T ∈ C.p) (hs : RowType C s n) (E : SYD)
    (h : ∀ j, pair C T (n+j) = E.value j) : Typed s E := by
  induction E generalizing s n with
  | nil => trivial
  | cons a E ih =>
    constructor
    · have he : pair C T n = a := h 0
      rw [← he]
      exact row_type ht hs
    · apply ih hs.next
      intro j
      rw [show n+1+j = n+(j+1) from by omega,h,value_succ]
      rfl

theorem Reads.typed {E : SYD} (r : Reads C T E) (ht : T ∈ C.p)
    (hs : RowType C s 0) : Typed s E :=
  typed_of_rows ht hs E fun j ↦ by rw [zero_add,r.rows]

theorem extracted_spec (ht : T ∈ C.p) (hs : RowType C s 0) {m : ℕ} (hm : T^m = 0) :
    Typed s (extract C T m) ∧ sig (extract C T m) = C.gradingSignature ∧
      HasColumns T (cols (extract C T m)) := by
  have r := extract_reads C hm
  exact ⟨r.typed ht hs,r.signature ht,r.columns ht⟩

end Signed

end BMSZ.Moment
