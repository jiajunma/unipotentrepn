import CombUnipotent.Orbit.Inverse931

/-! # Nonzero witness to the target mismatch in the published (9.31) -/

noncomputable section

namespace BMSZ.Orbit.SYD.Augmentation
open BMSZ.Analysis (Kind)

variable {s : Kind} {E F : SYD} {z a : Signs} {d k : ℕ}

/-- The two zero orbits, with signatures (2,2) and (1,1). This is
within the general definition of §9.5, outside Definition 10.1. -/
theorem zero_orbits :
    Typed .D [(2,2)] ∧ sig [(2,2)] = (2,2) ∧
    Typed .C [(1,1)] ∧ sig [(1,1)] = (1,1) ∧
    descend? [(2,2)] (1,1) = some [(1,1)] ∧
    DualPart.momentDescent [4] 2 = [2] ∧
    2 - ([4] : DualPart).tail.sum = 2 ∧
    ¬Good .D [4] 2 := by
  simp [Typed,RowOK,oddFree,quaternionic,sig,fc,descend?,augment,
    DualPart.momentDescent,DualPart.addFirst,Good,DualPart.RegularDescent]

/-- The input is a valid marked diagram. Its truncation is allowed.
The determinant exponent for the D target is zero. -/
theorem marked_term :
    let X : ILS := [(1,1)]
    X.ValidFor .C ∧ X.unmark = [(1,1)] ∧ X.contains (1,1) ∧
      ((X.truncate (1,1)).charTwistCM ((2 - 2 : ℤ) / 2)).unmark = [(0,0)] := by
  simp [ILS.ValidFor,ILS.IsSymplectic,ILS.unmark,ILS.contains,ILS.truncate,
    ILS.charTwistCM,ILS.charTwistCMRow]


theorem wrong_target :
    run .D (2,2) 1 1 [(1,1)] = some [(1,1),(0,0)] ∧
    sig [(1,1),(0,0)] ≠ (2,2) ∧
    run .D (2,2) 1 2 [(1,1)] = some [(2,2),(0,0)] ∧
    point [(2,2),(0,0)] = point [(2,2)] ∧ sig [(2,2),(0,0)] = (2,2) := by
  refine ⟨?_,by decide,?_,point_cons (point_pad []) _,by decide⟩
  · exact run_iff.mpr ⟨by decide,(1,1),by simp [RowOK,oddFree,quaternionic],by decide,rfl⟩
  · exact run_iff.mpr ⟨by decide,(2,2),by simp [RowOK,oddFree,quaternionic],by decide,rfl⟩

end BMSZ.Orbit.SYD.Augmentation
