import CombUnipotent.Analysis.CHHMatrix

/-! # Finite families of integrated vectors in the CHH argument -/

noncomputable section
namespace BMSZ.Analysis.Positive.CHH
open MeasureTheory
open scoped InnerProductSpace

variable {G Q : Type*} [Group G] [MeasurableSpace G]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {r : ℕ}

def total (dg : Measure G) (τ : Action G Q) (v : Fin r → Q)
    (f : Fin r → Fin r → G → ℂ) (i : Fin r) : Q :=
  ∑ b, ∫ x, f i b x • τ x (v b) ∂dg

def dot (u w : Fin r → Q) : ℂ := ∑ i, ⟪u i, w i⟫_ℂ

end BMSZ.Analysis.Positive.CHH
