import CombUnipotent.Orbit.Eigenflag.SplitSign
import CombUnipotent.Orbit.SignedInduction

/-! # The two exceptional signs in the six classical rows -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open ClassicalSpace.PolarOrbit

open SYD BMSZ.Analysis

variable {s : Kind} {E F : SYD}

/-- Quaternionic induction has even width and an even number
of source rows, including an empty source. -/
theorem quaternionic_ordinary (hp : Permitted s k E) (hq : quaternionic s) :
    exceptional (orthogonal s) k (cols E) = false := by
  obtain ⟨he,hf⟩ := hp.parity hq
  rw [exceptional,first_cols]
  split <;> simp <;> omega

theorem permitted_second (hp : Permitted s k E) : second (cols E) ≤ k := by
  rw [second_cols]
  exact hp.range

omit [FiniteDimensional ℂ V] in
/-- In the exceptional rows both multipliers are positive. -/
theorem exceptional_multipliers (hr : RowType C s 0) (hp : Permitted s k E)
    (ho : exceptional (orthogonal s) k (cols E) = true) :
    let j := position (cols E) k
    C.ε * (-1)^j = 1 ∧ C.d * (-1)^j = 1 := by
  have he := sign_at_gap hp.typed.partition.sorted hp.positive (permitted_second hp) ho
  rw [← hr.sign] at he
  have hn : ¬ quaternionic s := fun h ↦ Bool.false_ne_true ((quaternionic_ordinary hp h).symm.trans ho)
  have hs := hr.square
  rw [ite_eq_right hn] at hs
  have hd : C.d = C.ε := mul_left_cancel₀ (show C.ε ≠ 0 by
    intro h; simp [h] at hs) (hs.trans C.ε_sq.symm)
  exact ⟨he,by rw [hd]; exact he⟩

/-- The normalized Cartan action interchanges the two
complex flags precisely for the split bottom sign pair. -/
theorem cartan_exchange_iff (hr : RowType C s 0) (hp : Permitted s k E)
    (ht : T ∈ C.p) (hc : HasColumns T (induceComplex s k (cols E)))
    (ho : exceptional (orthogonal s) k (cols E) = true) (hP : admissible C T (cols E) k P) :
    P.map C.L ≠ P ↔ split_sign C T (position (cols E) k) := by
  have h₂ := permitted_second hp
  obtain ⟨h,hd⟩ := (exceptional_flag hp.typed.partition hp.positive h₂ ht.1 hc ho).mp hP
  have hg := gap_pattern hp.typed.partition hp.positive h₂ hc
  simp only [ho,↓reduceIte] at hg
  obtain ⟨he,hd'⟩ := exceptional_multipliers hr hp ho
  exact ⟨split_of_moved ht h (by omega),moved_of_split ht h hd he hd'⟩

end BMSZ.Orbit.Eigenflag
