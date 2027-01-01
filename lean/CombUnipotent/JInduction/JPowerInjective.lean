import CombUnipotent.JInduction.JPowerIff
import CombUnipotent.JInduction.JPowerLinear
import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- Two homogeneous operators agree if their pure-power tests coincide. -/
theorem power_read_injective (d : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] : Function.Injective (powerRead d (E := E)) := by
  intro A B h
  obtain ⟨L, hL⟩ := power_read_linear d E
  have hLsub : L (A - B) = L A - L B := map_sub L A B
  have htest : powerRead d (A - B) = powerRead d A - powerRead d B := by
    calc
      powerRead d (A - B) = L (A - B) := (hL (A - B)).symm
      _ = L A - L B := hLsub
      _ = powerRead d A - L B :=
        congrArg (fun x => x - L B) (hL A)
      _ = powerRead d A - powerRead d B :=
        congrArg (fun y => powerRead d A - y) (hL B)
  have hpower : powerRead d (A - B) = 0 := by
    calc
      powerRead d (A - B) = powerRead d A - powerRead d B := htest
      _ = powerRead d B - powerRead d B :=
        congrArg (fun x => x - powerRead d B) h
      _ = 0 := sub_self _
  have hdiff : A - B = 0 :=
    (power_read_zero_iff (E := E) d (A - B)).mp hpower
  exact sub_eq_zero.mp hdiff

end BMSZ.Counting.JInduction
