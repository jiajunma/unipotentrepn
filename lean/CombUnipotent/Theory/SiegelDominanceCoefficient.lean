import CombUnipotent.Theory.SiegelDominanceChain

/-! # The last nonzero term determines the difference of two weights -/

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

def coeff (b : Bool) (μ : Fin m → ℂ) (i j : Fin m) (r : ℕ) :=
  above b i j * ((r:ℂ) + 1) * (μ i - μ j - (r:ℂ) * spacing i j / 2)

theorem next_coeff (b : Bool) (μ : Fin m → ℂ) (i j : Fin m) (r : ℕ) :
    coeff b μ i j (r+1) =
      above b i j * (μ i - μ j - ((r+1:ℕ):ℂ) * spacing i j) + coeff b μ i j r := by
  unfold coeff
  push_cast
  ring

theorem equation (hu : Q.Jᴴ = Q.T) (p : Paired Q) (e : f ∈ Holomorphic Q)
    (hp : Peak s μ f) (hij : i < j) (r : ℕ) :
    A Q s i j (chain s i j f (r+1)) = coeff b μ i j r • chain s i j f r := by
  induction r with
  | zero =>
    rw [chain_step hu p e hp.1 hij,chain,hp.2 i j hij,map_zero,add_zero]
    simp [coeff]
  | succ r ih =>
    rw [chain_step hu p e hp.1 hij,ih,map_smul,next_coeff,add_smul]
    rfl

theorem difference [FiniteDimensional ℂ V] (hu : Q.Jᴴ = Q.T) (p : Paired Q)
    (d : Differential s V) (hf : f ∈ V) (e : f ∈ Holomorphic Q)
    (hp : Peak s μ f) (hn : f ≠ 0) (hij : i < j) (ha : above b i j ≠ 0) :
    ∃ r : ℕ, μ i - μ j = (r:ℂ) * spacing i j / 2 := by
  obtain ⟨r,hz,he⟩ := SiegelLadder.last hu p d hf e hp.1 hn hij
  have hc := equation hu p e hp hij r
  rw [he,map_zero] at hc
  have h₀ : coeff b μ i j r = 0 := (smul_eq_zero.mp hc.symm).resolve_right hz
  have hr : (r:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  exact ⟨r,sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left (mul_ne_zero ha hr))⟩

end BMSZ.Theory.SiegelDominance
