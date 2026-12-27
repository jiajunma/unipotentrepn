import CombUnipotent.Analysis.SphericalRootsCommutant

/-! # Defining weights of a simple restricted root -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  (h : Matched C R) (P : Simple R)

def top : Simple R → ℝ
  | .short .. => 2
  | _ => 1

def massFactor : Simple R → ℝ
  | .short .. => 2
  | .double .. => (2:ℝ)⁻¹
  | _ => 1

theorem massFactor_pos : 0 < massFactor P := by cases P <;> norm_num [massFactor]

theorem top_cases : top P = 1 ∨ top P = 2 := by cases P <;> simp [top]
theorem top_pos : 0 < top P := by rcases top_cases P with he|he <;> rw [he] <;> norm_num

theorem metric (t : Coord R.rank) : massFactor P * P.α t = ∑ i, P.v i * t i := by
  cases P <;> simp [massFactor,Simple.α,Simple.v,point,Pi.single_apply,ite_mul,sub_mul,
    add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]

theorem range (a : Slots R) :
    -top P ≤ Weights.axis P.v a ∧ Weights.axis P.v a ≤ top P := by
  rcases a with ⟨i,j,b⟩|i
  · cases P with
    | fork j k h | edge j k h =>
      have hj : j ≠ k := by omega
      cases b <;> norm_num [top,Weights.axis,Weights.pm,Simple.v,point,Pi.single_apply]
        <;> split_ifs <;> norm_num <;> omega
    | short j | double j =>
      cases b <;> norm_num [top,Weights.axis,Weights.pm,Simple.v,point,Pi.single_apply]
        <;> split_ifs <;> norm_num
  · simpa only [Weights.axis,neg_nonpos] using And.intro (top_pos P).le (top_pos P).le

def Deg (H : Seed C R) (P : Simple R) (d : ℝ) (X : Module.End ℂ V) :=
  Acts H (fun t ↦ d * P.α t) X

variable {P} {d e : ℝ}

namespace Deg

omit [FiniteDimensional ℂ V]

theorem mul (hx : Deg H P d X) (hy : Deg H P e Y) : Deg H P (d+e) (X*Y) := by
  unfold Deg at *
  simp only [add_mul]
  exact acts_mul hx hy

theorem theta (hx : Deg H P d X) : Deg H P (-d) (C.theta X) := by
  unfold Deg at *
  simp only [neg_mul]
  exact Acts.theta hx (fun t ↦ by rw [map_neg,mul_neg])

theorem opp (hx : Deg H P d X) : Deg H P d (-X) := by
  intro t
  rw [neg_mul,hx t,mul_neg,smul_neg]

theorem shift (hx : Deg H P d X) (i j) (he : entry H i j X ≠ 0) (t) :
    exponent H t j = d * P.α t + exponent H t i := acts_iff.mp hx i j he t

theorem diag (hx : Deg H P d X) (hd : d ≠ 0) (i) : entry H i i X = 0 := by
  by_contra he
  have hh := hx.shift i i he P.v
  rw [P.coroot] at hh
  apply hd
  linarith

theorem small (hx : Deg H P d X) (hd : top P < d) : X = 0 := by
  apply entry_ext (H := H)
  intro i j
  rw [map_zero]
  by_contra he
  have hh := hx.shift i j he P.v
  rw [P.coroot] at hh
  unfold exponent at hh
  linarith [(range P (H.spectrum.enum i)).1,(range P (H.spectrum.enum j)).2]

theorem low (hx : Deg H P d X) (hd : 0 < d) (i)
    (hl : exponent H P.v i = -top P) : X (H.D.b i) = 0 := by
  apply H.D.b.repr.injective
  ext j
  rw [map_zero,zero_apply]
  by_contra he
  have hh := hx.shift j i he P.v
  rw [P.coroot,hl] at hh
  unfold exponent at hh
  linarith [(range P (H.spectrum.enum j)).1]

theorem high (hx : Deg H P d X) (hd : d < 0) (i)
    (hl : exponent H P.v i = -top P) (x : V) : H.D.b.coord i (X x) = 0 := by
  have he : (H.D.b.coord i).comp X = 0 := by
    apply H.D.b.ext
    intro j
    change entry H i j X = 0
    by_contra he
    have hh := hx.shift i j he P.v
    rw [P.coroot,hl] at hh
    unfold exponent at hh
    linarith [(range P (H.spectrum.enum j)).1]
  exact DFunLike.congr_fun he x

end Deg

omit [FiniteDimensional ℂ V] in
theorem theta_radial (H : Seed C R) (t : Coord R.rank) : C.theta (H.scale t) = H.scale (-t) := by
  ext x
  obtain ⟨y,rfl⟩ := Conjugacy.L_surj C x
  rw [C.theta_L,scale_L,neg_neg]

theorem exp_square (A : Module.End ℂ V) (ha : A ^ 3 = 0) :
    ex (matrices C) A = 1 + A + (2:ℂ)⁻¹ • (A*A) := by
  apply (matrices C).injective
  have he := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (matrices C A)
  rw [ex_map,← he.tsum_eq,tsum_eq_sum (s := Finset.range 3)]
  · rw [show (2:ℂ)⁻¹ • (A*A) = (2:ℝ)⁻¹ • (A*A) from by
      rw [← IsScalarTower.algebraMap_smul ℂ (2:ℝ)⁻¹]; simp]
    norm_num [Finset.sum_range_succ,NormedSpace.expSeries_apply_eq,Nat.factorial,sq]
  intro i hi
  have hz : A^i = 0 := pow_eq_zero_of_le (by simpa using hi) ha
  rw [NormedSpace.expSeries_apply_eq,← map_pow,hz,map_zero,smul_zero]

end BMSZ.Analysis.Positive.ClassicalRoots.Native
