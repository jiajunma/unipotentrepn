import CombUnipotent.Theory.SectionFull

/-! # Recover the parabolic action on the fibre from dense evaluation at the identity -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]

variable [TopologicalSpace G] {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
    {A : Decomposition Q dk} {X : Action H} {Y : Action G} {S : Sections A X Y}
    {Z : Set (ℝ → G)}

/-- The fibre operator includes the normalizing square root.
The lift of the Levi quotient need not be a homomorphism. -/
def weight (S : Sections A X Y) (q : Q) : X.V →L[ℂ] X.V :=
  (Real.sqrt (A.δ q) : ℂ) • InducedUnitary.operators X (S.levi q)

theorem covariance (S : Sections A X Y) (q : Q) (a : G) (y : Y.V) :
    S.realize y (q*a) = weight S q (S.realize y a) := S.covariance q a y

theorem at_one (S : Sections A X Y) (q : Q) (y : Y.V) :
    weight S q (value S 1 y) = S.realize y q.val := by
  change weight S q (S.realize y 1) = _
  simpa only [mul_one] using (covariance S q 1 y).symm

theorem weight_one (h : DenseRange (value S 1)) (v : X.V) :
    weight S 1 v = v :=
  congrFun (h.equalizer (weight S 1).continuous continuous_id
    (funext fun y ↦ at_one S 1 y)) v

theorem weight_mul (h : DenseRange (value S 1)) (q r : Q) (v : X.V) :
    weight S (q*r) v = weight S q (weight S r v) := by
  refine congrFun (h.equalizer (weight S (q*r)).continuous
    ((weight S q).continuous.comp (weight S r).continuous) (funext fun y ↦ ?_)) v
  simp only [Function.comp_apply,at_one]
  exact covariance S q r y

theorem weight_inverse (h : DenseRange (value S 1)) (q : Q) (v : X.V) :
    weight S q⁻¹ (weight S q v) = v := by
  rw [← weight_mul h,inv_mul_cancel,weight_one h]

theorem dense_product {B : Action M} {S : Sections A (tensor B X) Y}
    (h : ∀ (b : B.V) (x : X.V), ∃ y, S.realize y 1 = Analysis.pureTensor b x) :
    DenseRange (value S 1) := by
  let R := (value S 1).toLinearMap.range
  intro v
  change v ∈ R.topologicalClosure
  refine Analysis.CompletedTensor.induct (E := B.V) (F := X.V)
    (P := fun w ↦ w ∈ R.topologicalClosure) v R.isClosed_topologicalClosure ?_
      (fun _ _ ↦ R.topologicalClosure.add_mem)
  exact fun b x ↦ R.le_topologicalClosure (h b x)

end SmoothInduction

end BMSZ.Theory
