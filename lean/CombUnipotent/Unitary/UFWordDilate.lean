import CombUnipotent.Unitary.UFWordModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology InnerProductSpace ComplexConjugate

variable {V ι τ : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Scaling all letters contributes one power per occurrence. -/
theorem frequency_word_dilate (B : ι → V →ₗ[ℂ] V) (x : V) (z : ℂ) (a : List ι) :
    frequencyWord (fun i => z • B i) a x = z ^ a.length • frequencyWord B a x := by
  induction a with
  | nil => simp [frequencyWord]
  | cons i a ih =>
      change (z • B i) (frequencyWord (fun i => z • B i) a x) =
        z ^ (i :: a).length • B i (frequencyWord B a x)
      rw [ih, LinearMap.smul_apply, map_smul, smul_smul, List.length_cons, pow_succ']

end BMSZ.Theory.Paper.JAMS
