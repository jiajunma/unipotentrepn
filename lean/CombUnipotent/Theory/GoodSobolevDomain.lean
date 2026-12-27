import CombUnipotent.Theory.GoodGrowthSmooth

/-! # Hilbert tuples of all weak compact derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodSobolev
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell Analysis.OpenCell.Closure Analysis.OpenCell.Compact
open Filter Topology
open scoped InnerProductSpace

variable {E H ι : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] (j : E →L[ℂ] H)
  (D : ι → E →L[ℂ] E)

/-- The integration by parts equations for derivatives of every order. -/
def domain : Submodule ℂ (List ι → H) where
  carrier := {u | ∀ i w x, ⟪j x,u (i :: w)⟫_ℂ = -⟪j (D i x),u w⟫_ℂ}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv i w x
    simp only [Pi.add_apply,inner_add_right,hu i w x,hv i w x,neg_add]
  smul_mem' := by
    intro c u hu i w x
    simp only [Pi.smul_apply,inner_smul_right,hu i w x,mul_neg]

theorem closed : IsClosed (domain j D : Set (List ι → H)) := by
  change IsClosed {u : List ι → H | ∀ i w x, ⟪j x,u (i :: w)⟫_ℂ = -⟪j (D i x),u w⟫_ℂ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_const.inner (continuous_apply _))
      (continuous_const.inner (continuous_apply _)).neg

/-- A weak smooth vector has an antecedent in the smooth model.
No topological comparison is required. -/
def Lifts : Prop := ∀ u ∈ domain j D, ∃ x, j x = u []

/-- Skewness on the dense smooth domain. -/
def Skew : Prop := ∀ i x y, ⟪j x,j (D i y)⟫_ℂ = -⟪j (D i x),j y⟫_ℂ

def op : List ι → E →L[ℂ] E
  | [] => .id ℂ E
  | i :: w => (D i).comp (op w)

def jet : E →L[ℂ] (List ι → H) := ContinuousLinearMap.pi (fun w ↦ j.comp (op D w))

theorem jet_nil (x : E) : jet j D x [] = j x := rfl

theorem jet_cons (i : ι) (w : List ι) (x : E) : jet j D x (i :: w) = j (D i (op D w x)) := rfl

theorem jet_mem (h : Skew j D) (x : E) : jet j D x ∈ domain j D :=
  fun i w y ↦ h i y (op D w x)

end BMSZ.Theory.GoodSobolev
