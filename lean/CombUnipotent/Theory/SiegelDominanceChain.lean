import CombUnipotent.Theory.SiegelLadderLower

/-! # The Cartan weight of each lowering word -/

noncomputable section

namespace BMSZ.Theory.SiegelDominance
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation
open SiegelLadder

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}

def spacing (i j : Fin m) := (w i i - w i j) - (w j i - w j j)

theorem chain_weight (hu : Q.Jᴴ = Q.T) (p : Paired Q) (e : f ∈ Holomorphic Q)
    (hw : Weight s μ f) (i j k : Fin m) (r : ℕ) :
    A Q s k k (chain s i j f r) =
      (μ k + (r:ℂ) * (w k j - w k i)) • chain s i j f r := by
  induction r with
  | zero => rw [chain,Nat.cast_zero,zero_mul,add_zero,hw]
  | succ r ih =>
    have hz := chain_mem (s := s) (fun _ _ _ _ ↦ holomorphic _ _ _ _) e i j r
    rw [chain,sub_eq_iff_eq_add.mp (cartan hu p hz s k j i),ih,map_smul,
      Nat.cast_succ,add_mul,one_mul,← add_assoc,add_smul (_ + _),add_comm]

theorem chain_step (hu : Q.Jᴴ = Q.T) (p : Paired Q) (e : f ∈ Holomorphic Q)
    (hw : Weight s μ f) (hij : i < j) (r : ℕ) :
    A Q s i j (chain s i j f (r+1)) =
      (above b i j * (μ i - μ j - (r:ℂ) * spacing i j)) • chain s i j f r +
        A Q s j i (A Q s i j (chain s i j f r)) := by
  have hz := chain_mem (s := s) (fun _ _ _ _ ↦ holomorphic _ _ _ _) e i j r
  rw [chain,sub_eq_iff_eq_add.mp (SiegelLadder.opposite hu p hz s hij),
    chain_weight hu p e hw,chain_weight hu p e hw,← sub_smul,smul_smul]
  congr 2
  unfold spacing
  ring

end BMSZ.Theory.SiegelDominance
