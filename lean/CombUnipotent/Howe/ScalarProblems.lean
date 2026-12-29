import CombUnipotent.Howe.ScalarGraph

/-!
# Discharging the auxiliary pair list in the integral argument

The finite Howe test is proved for every appearing scalar problem.
The stronger oscillator criterion is used only on the actual upper
and lower families selected by the existing integral construction.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral

namespace OscillatorChoice.Rallis

theorem Problem.scalar_fields (P : Problem) : P.howePair.Howe ∧ P.howePair.Closed :=
  ⟨OrdinaryPair.restricted_howe P.normalizedModel P.appears,
    OrdinaryPair.restricted_closed P.normalizedModel P.appears⟩

theorem Problem.scalar_ordinary (P : Problem) : P.Ordinary :=
  P.of_bilinear P.scalar_fields.2 P.scalar_fields.1

end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
