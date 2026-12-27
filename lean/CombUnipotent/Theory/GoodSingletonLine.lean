import CombUnipotent.Theory.GoodSingletonJoint

/-! # Recovering the oscillator line from nonvanishing and Howe multiplicity -/

noncomputable section

namespace BMSZ.Theory.GoodSingleton
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds GoodParameter
open Analysis.Heisenberg Analysis.SectionTen

variable {P : GoodCoinvariant.Pair} [Subsingleton P.source.G] [Subsingleton P.target.G]
  (m : P.Howe) (hs : GLUnitary.line 1 ∈ P.source.cw) (ht : GLUnitary.line 1 ∈ P.target.cw)

include m hs ht in
theorem oscillatorLine [SeparatingDual ℂ P.W.V] [Nontrivial P.W.V] :
    Nonempty (P.W.V ≃L[ℂ] ℂ) := by
  obtain ⟨w,hw⟩ := exists_ne (0 : P.W.V)
  obtain ⟨u,hu⟩ := SeparatingDual.exists_eq_one (R := ℂ) hw
  have e (x : P.W.V) : u x • w = x := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro v
    obtain ⟨c,hc⟩ := multiple m hs ht u v w hu
    rw [map_smul,hc,hc,hu,smul_eq_mul,mul_one,mul_comm]
  let i : P.W.V ≃ₗ[ℂ] ℂ := {
    toLinearMap := u.toLinearMap
    invFun z := z • w
    left_inv := e
    right_inv := fun z ↦ by
      change u (z • w) = z
      rw [map_smul,hu,smul_eq_mul,mul_one] }
  exact ⟨⟨i,u.continuous,continuous_id.smul continuous_const⟩⟩

/-- For each chosen oscillator on zero defining spaces we only
require a nonzero Hausdorff locally convex model. -/
def Nonzero (M : Models) : Prop :=
  ∀ s, M.pair s (0,0) (0,0) →
    Nontrivial (M.W s (0,0) (0,0)).V ∧ PolynormableSpace ℂ (M.W s (0,0) (0,0)).V

end BMSZ.Theory.GoodSingleton
