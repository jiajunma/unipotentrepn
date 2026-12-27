import CombUnipotent.Analysis.SphericalRootsMixed

/-! # Extracting the torus coordinate from the extremal slots -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  {P : Simple R}
  {i : Fin (Module.finrank ℂ V)} {d : ℝ}

def value (x : Block.X P) (a : ℝ) : ℂ :=
  basic ((∑ i, x.1 i ^ 2:ℝ):ℂ) (((∑ i, x.2 i ^ 2)/2:ℝ):ℂ) a

theorem value_zero (x : Block.X P) : value x 0 = 1 := by simp [value,basic]

theorem value_low (x : Block.X P) : value x (-top P) =
    (exp (top P * (2 * Shell.height x)) : ℂ) := by
  rcases top_cases P with ht|ht
  · have hz : P.n = 0 := by cases P <;> first | rfl | norm_num [top] at ht
    have hz' : ∑ i, x.2 i ^ 2 = 0 := Finset.sum_eq_zero (fun i _ ↦ by have := i.isLt; omega)
    have he : exp (2 * Shell.height x) = 1 + ∑ i, x.1 i ^ 2 := by
      apply (sq_eq_sq₀ (exp_pos _).le (by positivity)).mp
      rw [Shell.two_height,Shell.size,hz',add_zero]
    rw [value,basic,ht,one_mul,he,hz']
    push_cast
    ring
  rw [value,basic,ht,two_mul (2 * Shell.height x),exp_add,← sq,Shell.two_height,Shell.size]
  push_cast
  ring

theorem pivot (P : Simple R) (j : Fin R.rank) :
    P.v j = 0 ∨ P.v j = -top P ∨ P.v j = top P := by
  cases P with
  | edge i k h =>
    norm_num [top,Simple.v,point,Pi.single_apply]; split_ifs <;> norm_num
  | fork i k h =>
    have h' : i ≠ k := by omega
    norm_num [top,Simple.v,point,Pi.single_apply]; split_ifs <;> norm_num
    omega
  | short i | double i => norm_num [top,Simple.v,point,Pi.single_apply]; split_ifs <;> norm_num <;> tauto

theorem read_axis {q : Coord R.rank} {x : Block.X P}
    (he : ∀ i, Minor H P i → (exp (exponent H q i) : ℂ) = value x (exponent H P.v i)) :
    q = (-(2 * Shell.height x)) • P.v := by
  have hc : 0 < R.copies := by rcases R.copies_cases with h|h <;> omega
  ext j
  let i (b : Bool) := H.spectrum.enum.symm (.inl (j,⟨0,hc⟩,b))
  have hp (t) : exponent H t (i true) = t j := by simp [exponent,i,Weights.axis,Weights.pm]
  have hn (t) : exponent H t (i false) = -t j := by simp [exponent,i,Weights.axis,Weights.pm]
  rw [Pi.smul_apply,smul_eq_mul]
  rcases pivot P j with h|h|h
  · have hh := he _ (neutral_minor h hp)
    rw [hp,hp,h,value_zero,← Complex.ofReal_one,Complex.ofReal_inj,Real.exp_eq_one_iff] at hh
    rw [h,mul_zero,hh]
  · have hh := he _ (low_minor ((hp P.v).trans h))
    rw [hp,hp,h,value_low,Complex.ofReal_inj,Real.exp_injective.eq_iff] at hh
    rw [h,hh]
    ring
  · have hh := he _ (low_minor ((hn P.v).trans (congrArg Neg.neg h)))
    rw [hn,hn,h,value_low,Complex.ofReal_inj,Real.exp_injective.eq_iff] at hh
    rw [h,neg_eq_iff_eq_neg.mp hh]
    ring


end BMSZ.Analysis.Positive.ClassicalRoots.Native
