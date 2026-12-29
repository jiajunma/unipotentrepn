import CombUnipotent.CountingProof.Relevant

/-! # Signatures occurring in the good-parity parameters -/

namespace BMSZ.Theory.GoodParameter.Parameter
open Analysis (Kind)
open DualPart Orbit Counting

def Valid (s : Kind) (z : Signs) : Prop :=
  ∃ xs : DualPart, OrbitInput xs (root s) ∧ Counting.Form xs s z

end BMSZ.Theory.GoodParameter.Parameter
