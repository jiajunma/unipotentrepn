import CombUnipotent.Theory.SiegelLadderCommutator

/-! # A strictly increasing score on raising operators -/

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

def level (Q : Form (Fin m) b) (s : Bool) : End ℂ (H Q → ℂ) :=
  ∑ k : Fin m, (k.rev.val : ℂ) • A Q s k k

theorem sum_w (i : Fin m) : (∑ k, (k.rev.val : ℂ) * w k i) = i.rev.val - (i.val:ℂ) := by
  have he (k : Fin m) : k.rev = i ↔ k = i.rev :=
    ⟨fun e ↦ by rw [← e,Fin.rev_rev],fun e ↦ by rw [e,Fin.rev_rev]⟩
  simp [w,he,mul_sub,Finset.sum_sub_distrib]

def gain (i j : Fin m) : ℂ := 2 * ((j.val:ℂ) - i.val)

theorem gain_value (i j : Fin m) :
    (∑ k, (k.rev.val : ℂ) * (w k i - w k j)) = gain i j := by
  simp only [mul_sub,Finset.sum_sub_distrib,sum_w]
  simp only [gain,Fin.val_rev,
    Nat.cast_sub (show i.val + 1 ≤ m by omega),Nat.cast_sub (show j.val+1 ≤ m by omega),
    Nat.cast_add,Nat.cast_one]
  ring

theorem gain_positive (h : i < j) : 0 < (gain i j).re := by
  simpa [gain,Complex.mul_re] using h

theorem level_mem (d : Differential s V) (hf : f ∈ V) : level Q s f ∈ V := by
  simp only [level,LinearMap.sum_apply,LinearMap.smul_apply]
  exact V.sum_mem fun k _ ↦ V.smul_mem _ (d _ (root_skew _ _ _ _) f hf)

theorem level_comm (hu : Q.Jᴴ = Q.T) (p : Paired Q) (hf : f ∈ Holomorphic Q)
    (s : Bool) (i j : Fin m) :
    level Q s (A Q s i j f) - A Q s i j (level Q s f) = gain i j • A Q s i j f := by
  simp only [level,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    ← Finset.sum_sub_distrib,← smul_sub,cartan hu p hf,smul_smul,
    ← Finset.sum_smul,gain_value]

theorem level_shift (hu : Q.Jᴴ = Q.T) (p : Paired Q) (hf : f ∈ Holomorphic Q)
    {c : ℂ} (h : level Q s f = c • f) (i j : Fin m) :
    level Q s (A Q s i j f) = (c + gain i j) • A Q s i j f := by
  rw [sub_eq_iff_eq_add.mp (level_comm hu p hf s i j),h,map_smul,add_smul,add_comm]

theorem level_diag (hu : Q.Jᴴ = Q.T) (p : Paired Q) (hf : f ∈ Holomorphic Q)
    {c : ℂ} (h : level Q s f = c • f) (i : Fin m) :
    level Q s (A Q s i i f) = c • A Q s i i f := by
  rw [level_shift hu p hf h,gain,sub_self,mul_zero,add_zero]

end BMSZ.Theory.SiegelLadder
