import CombUnipotent.Annihilator.RealCut
import CombUnipotent.Annihilator.MeanWall
import CombUnipotent.Annihilator.IntegralTest
import CombUnipotent.Continuation.Counting

/-! # Selecting the regular labels of the real cell filtration

The local basis indices are retained as a dependent family. This allows
the ambient continuation action to mix cells away from the diagonal.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Wall Module JInduction
open scoped Classical

/-- Embed the labels from the selected cells into the original index set. -/
def selectedIndices {C : Type} (I : C → Type) (B : C → Prop) :
    (Σ c : {c // B c}, I c.val) ↪ (Σ c, I c) :=
  Function.Embedding.sigmaMap (Function.Embedding.subtype B)
    (fun _ ↦ Function.Embedding.refl _)

/-- The span in the original coherent space, prior to restricting any representation. -/
def cellSpan {C V : Type} [AddCommGroup V] [Module ℂ V] {I : C → Type}
    (b : Basis (Σ c, I c) ℂ V) (B : C → Prop) : Submodule ℂ V :=
  basal b (Set.range (selectedIndices I B))

end BMSZ.Counting.Continuation.AV
