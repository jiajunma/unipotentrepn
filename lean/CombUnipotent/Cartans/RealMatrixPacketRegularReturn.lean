import CombUnipotent.Cartans.RealMatrixPacketRegularNormal

/-! # The inverse returning normalizer from the Langlands quotient -/

noncomputable section

namespace BMSZ.Counting.Cartans.OrbitTable
open Module Representation
open scoped Classical ComplexConjugate Real

open CartanB CartanB.Langlands

namespace RealLabels

variable {G L : Type} [Group G] [AddCommGroup L] {T : OrbitTable G}
  {M : T.Chambers} (D : T.RealLabels M L)

theorem unique (i : T.C) (x : D.X (D.torus i)) :
    Function.Injective (fun n : D.N (D.torus i) ↦ n • x) := by
  intro n m h
  apply D.faithful i
  apply realIncl_injective
  apply mul_right_cancel (b := D.read i (D.param _ x).frame)
  rw [← D.left,← D.left]
  exact congrArg (fun z ↦ D.read i (D.param _ z).frame) h

theorem returned (i : T.C) (k : T.stab i) :
    ∃ n : D.N (D.torus i), n • D.seed i = k.val • D.seed i := by
  apply (D.quotient _ _ _).mp
  rw [D.equivariant,D.origin,T.shift_base]

def returning (i : T.C) (k : T.stab i) : D.N (D.torus i) := (D.returned i k).choose

theorem returning_eq (i : T.C) (k : T.stab i) :
    D.returning i k • D.seed i = k.val • D.seed i :=
  (D.returned i k).choose_spec

theorem inverse_lift (i : T.C) (k : T.stab i) :
    D.normal i (D.returning i k) = (M i).lift k⁻¹ := by
  apply realIncl_injective
  apply mul_right_cancel (b := (M i).q)
  rw [(M i).square,← D.mark,← D.left,D.returning_eq,D.right]
  rfl

def reindex (i : T.C) (k : T.stab i) := Equiv.mulRight (D.returning i k)

theorem square (i : T.C) (k : T.stab i) (n : D.N (D.torus i)) :
    D.normal i (D.reindex i k n) = D.normal i n * (M i).lift k⁻¹ := by
  change D.normal i (n * D.returning i k) = _
  rw [map_mul,D.inverse_lift]

def label (i : T.C) (n : D.N (D.torus i)) (w : T.ambient) : Atom.Tag D.H D.weight :=
  ⟨D.torus i,D.param _ (n • (w • D.seed i))⟩

theorem change (i : T.C) (k : T.stab i) (n : D.N (D.torus i)) (w : T.ambient) :
    D.label i n (w*k.val) = D.label i (D.reindex i k n) w := by
  change D.label i n _ = D.label i (n * D.returning i k) w
  rw [label,label,mul_smul,← D.returning_eq,
    ← smul_comm (D.returning i k) w,mul_smul]

end RealLabels

end BMSZ.Counting.Cartans.OrbitTable
