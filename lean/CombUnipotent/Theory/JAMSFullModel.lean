import CombUnipotent.Theory.JAMSAdjointImage
import CombUnipotent.Theory.JAMSAdjointModel

/-! # Finite-dimensional sources for full group conjugation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped TensorProduct InnerProductSpace

variable {f : Family} {n : ℕ}

/-- A finite-dimensional source of enveloping elements. Operators induce
the actual conjugations under the linear map. Their adjoints are indexed
by the same group. No injectivity of the linear map is needed. -/
structure FullModel (f : Family) (n : ℕ) (s : f.fullGroup n → f.fullGroup n) where
  V : Type
  [norm : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
  [fin : FiniteDimensional ℂ V]
  d : f.fullGroup n → Module.End ℂ V
  q : V →ₗ[ℂ] f.U n
  adj (g : f.fullGroup n) (v w : V) : inner ℂ (d g v) w = inner ℂ v (d (s g) w)
  equiv (g : f.fullGroup n) (v : V) : q (d g v) = f.fullAction n g (q v)

attribute [instance] FullModel.norm FullModel.ip FullModel.fin

/-- An element in the image of a finite source with the specified adjoints. -/
def represented (s : f.fullGroup n → f.fullGroup n) (u : f.U n) : Prop :=
  ∃ P : FullModel f n s, ∃ v : P.V, P.q v = u

end BMSZ.Theory.Paper.JAMS.Family
