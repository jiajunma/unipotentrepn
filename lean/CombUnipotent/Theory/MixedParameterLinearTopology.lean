import CombUnipotent.Theory.MixedParameterLinearHaar

/-! # Closed parabolics in the two locally compact linear groups -/

noncomputable section
namespace BMSZ.Theory.MixedParameter.Segment
open MeasureTheory Matrix
open GoodUnitary (Slots)
open scoped Classical Matrix NNReal

namespace Reduction
variable {ι : Type} [DecidableEq ι] [Fintype ι] {R : Type} [NormedDivisionRing R]

theorem units_local [LocallyCompactSpace R] : LocallyCompactSpace (GL ι R) := by
  let : LocallyCompactSpace (Matrix ι ι R) := inferInstanceAs (LocallyCompactSpace (ι → ι → R))
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

theorem units_count [SecondCountableTopology R] : SecondCountableTopology (GL ι R) := by
  let : SecondCountableTopology (Matrix ι ι R) :=
    inferInstanceAs (SecondCountableTopology (ι → ι → R))
  let : SecondCountableTopology (Matrix ι ι R)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

theorem closed_tri {α : Type} [LT α] (a : ι → α) :
    IsClosed {g : GL ι R | g.val.BlockTriangular a} := by
  have e : {g : GL ι R | g.val.BlockTriangular a} =
      ⋂ j, ⋂ l, ⋂ (_ : a l < a j), {g : GL ι R | g.val j l = 0} := by
    ext g
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,BlockTriangular]
  rw [e]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun l ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq ((continuous_apply l).comp ((continuous_apply j).comp
    (show Continuous (fun g : GL ι R ↦ (g.val : ι → ι → R)) from Units.continuous_val)))
    continuous_const

end Reduction
end BMSZ.Theory.MixedParameter.Segment
