import CombUnipotent.Theory.SiegelLadderPair

/-! # Finite strings of lowering operators -/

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

def chain (s : Bool) (i j : Fin m) (f : H Q → ℂ) : ℕ → H Q → ℂ
  | 0 => f
  | r+1 => A Q s j i (chain s i j f r)

def score (μ : Fin m → ℂ) := ∑ k : Fin m, (k.rev.val : ℂ) * μ k

theorem scored (hw : Weight s μ f) : level Q s f = score μ • f := by
  simp only [level,LinearMap.sum_apply,LinearMap.smul_apply,hw _,smul_smul,
    ← Finset.sum_smul,score]

theorem chain_mem (d : Differential s V) (hf : f ∈ V) (i j : Fin m) (r : ℕ) :
    chain s i j f r ∈ V := by
  induction r with
  | zero => exact hf
  | succ r ih => exact d _ (root_skew _ _ _ _) _ ih

theorem chain_score (hu : Q.Jᴴ = Q.T) (p : Paired Q) (e : f ∈ Holomorphic Q)
    (hw : Weight s μ f) (i j : Fin m) (r : ℕ) :
    level Q s (chain s i j f r) = (score μ + (r:ℂ) * gain j i) • chain s i j f r := by
  induction r with
  | zero => rw [chain,Nat.cast_zero,zero_mul,add_zero,scored hw]
  | succ r ih =>
    have hz := chain_mem (s := s) (fun _ _ _ _ ↦ holomorphic _ _ _ _) e i j r
    rw [chain,level_shift hu p hz ih,Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem gain_ne (h : i < j) : gain j i ≠ 0 := by
  have he : gain j i = -gain i j := by unfold gain; ring
  rw [he,neg_ne_zero]
  intro hz
  have ha := gain_positive h
  rw [hz,Complex.zero_re] at ha
  exact lt_irrefl _ ha

theorem last [FiniteDimensional ℂ V] (hu : Q.Jᴴ = Q.T) (p : Paired Q)
    (d : Differential s V) (hf : f ∈ V) (e : f ∈ Holomorphic Q)
    (hw : Weight s μ f) (hn : f ≠ 0) (hij : i < j) :
    ∃ r : ℕ, chain s i j f r ≠ 0 ∧ chain s i j f (r+1) = 0 := by
  by_contra h
  have he (r : ℕ) : chain s i j f r ≠ 0 := by
    induction r with
    | zero => exact hn
    | succ r ih => exact fun hz ↦ h ⟨r,ih,hz⟩
  have hi : Function.Injective (fun r : ℕ ↦ score μ + (r:ℂ) * gain j i) := by
    intro a b hab
    exact_mod_cast mul_right_cancel₀ (gain_ne hij) (add_left_cancel hab)
  apply Set.infinite_range_of_injective hi
  apply (finite (level Q s) (fun _ ↦ level_mem d)).subset
  rintro _ ⟨r,rfl⟩
  exact ⟨_,chain_mem d hf i j r,he r,chain_score hu p e hw i j r⟩

end BMSZ.Theory.SiegelLadder
