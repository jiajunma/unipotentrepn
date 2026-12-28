import CombUnipotent.Theory.SiegelDominanceCoefficient

/-! # Monotonicity on the positive half of a paired basis -/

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

theorem spacing_nonneg (hij : i < j) : 0 ≤ (spacing i j).re := by
  simp only [spacing,w,ite_eq_right hij.ne,ite_eq_right hij.ne']
  split_ifs <;> norm_num

theorem root_ne (hij : i < j) (h : b = true ∨ j ≠ i.rev) : above b i j ≠ 0 := by
  rcases h with rfl|he
  · simp only [above,ite_eq_left hij,SiegelGenerator.sign]
    split_ifs <;> norm_num
  simp [above,hij,he]

theorem reverse (p : Paired Q) (hw : Weight s μ f) (hn : f ≠ 0) (i : Fin m) :
    μ i.rev = -μ i := by
  have he : Q.root i.rev i.rev = - Q.root i i := by
    rw [Form.root,Form.root,p.diagonal,p.diagonal,Fin.rev_rev,neg_sub]
  apply smul_left_injective ℂ hn
  dsimp only
  rw [← hw i.rev,diag,he,map_neg,LinearMap.neg_apply,neg_smul,← hw i,diag]

theorem middle (p : Paired Q) (hw : Weight s μ f) (hn : f ≠ 0) (hi : i.rev = i) :
    μ i = 0 := by
  have he := reverse p hw hn i
  rw [hi] at he
  have h : (2:ℂ) * μ i = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact he
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem decrease [FiniteDimensional ℂ V] (hu : Q.Jᴴ = Q.T) (p : Paired Q)
    (d : Differential s V) (hf : f ∈ V) (e : f ∈ Holomorphic Q)
    (hp : Peak s μ f) (hn : f ≠ 0) (hij : i < j) (h : b = true ∨ j ≠ i.rev) :
    (μ j).re ≤ (μ i).re := by
  obtain ⟨r,hr⟩ := difference hu p d hf e hp hn hij (root_ne hij h)
  have he := congrArg Complex.re hr
  simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero] at he
  have hs := spacing_nonneg hij
  apply sub_nonneg.mp
  rw [he]
  positivity

end BMSZ.Theory.SiegelDominance
