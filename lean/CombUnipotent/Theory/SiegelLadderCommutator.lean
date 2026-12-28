import CombUnipotent.Theory.SiegelLadderMatrix

/-! # Cartan and opposite-root commutation on regular functions -/

noncomputable section

namespace BMSZ.Theory.SiegelLadder
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}

theorem cartan_matrix (p : Paired Q) (s : Bool) (k i j : Fin m) :
    bracket s (root Q s k k) (root Q s i j) = (w k i - w k j) • root Q s i j := by
  cases s
  · change SiegelHighest.comm (Q.root j i) (Q.root k k) = _ • Q.root j i
    have h := bracket_weight p k j i
    rw [← neg_sub (w k j),neg_smul,← h,SiegelHighest.comm,SiegelHighest.comm,neg_sub]
  exact bracket_weight p k i j

theorem cartan (hu : Q.Jᴴ = Q.T) (p : Paired Q) (hf : f ∈ Holomorphic Q)
    (s : Bool) (k i j : Fin m) :
    A Q s k k (A Q s i j f) - A Q s i j (A Q s k k f) = (w k i - w k j) • A Q s i j f := by
  unfold A
  rw [D.bracket hu s hf (root_skew _ _ _ _) (root_skew _ _ _ _),
    cartan_matrix p,map_smul,LinearMap.smul_apply]

theorem commute (hu : Q.Jᴴ = Q.T) (p : Paired Q) (hf : f ∈ Holomorphic Q)
    (s : Bool) (k i : Fin m) :
    A Q s k k (A Q s i i f) = A Q s i i (A Q s k k f) := by
  apply sub_eq_zero.mp
  rw [cartan hu p hf,sub_self,zero_smul]

theorem pair_matrix (p : Paired Q) (s : Bool) (hij : i < j) :
    bracket s (root Q s i j) (root Q s j i) = above b i j • (Q.root i i - Q.root j j) := by
  cases s <;> exact p.bracket i j hij

theorem opposite (hu : Q.Jᴴ = Q.T) (p : Paired Q) (hf : f ∈ Holomorphic Q)
    (s : Bool) (hij : i < j) :
    A Q s i j (A Q s j i f) - A Q s j i (A Q s i j f) =
      above b i j • (A Q s i i f - A Q s j j f) := by
  rw [diag,diag]
  unfold A
  rw [D.bracket hu s hf (root_skew _ _ _ _) (root_skew _ _ _ _),
    pair_matrix p s hij,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply]

end BMSZ.Theory.SiegelLadder
