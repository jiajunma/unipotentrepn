import CombUnipotent.Analysis.SphericalRootsGenerators

/-! # The defining rows used to read the rank-one projection -/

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

def Minor (H : Seed C R) (P : Simple R) (i : Fin (Module.finrank ℂ V)) :=
  ∃ q : Coord R.rank, P.α q = 2 ∧ ∀ j, exponent H q i ≤ exponent H q j

theorem low_minor (hl : exponent H P.v i = -top P) : Minor H P i :=
  ⟨P.v,P.coroot,fun j ↦ hl.trans_le (range P (H.spectrum.enum j)).1⟩

theorem neutral_minor {j : Fin R.rank} (hv : P.v j = 0)
    (he : ∀ t, exponent H t i = t j) : Minor H P i := by
  have ha : P.α (point j) = 0 := by
    have hh := metric P (point j)
    simp [point,Pi.single_apply,mul_ite,hv] at hh
    exact hh.resolve_left (massFactor_pos P).ne'
  let q := P.v - (2:ℝ) • point j
  have hq : P.α q = 2 := by rw [map_sub,map_smul,ha,smul_zero,sub_zero,P.coroot]
  have hb (a : Fin R.rank) : -2 ≤ q a ∧ q a ≤ 2 := by
    by_cases h : a = j
    · subst a; simp [q,hv,point]
    have hc : 0 < R.copies := by rcases R.copies_cases with h|h <;> omega
    have hh := range P (.inl (a,⟨0,hc⟩,true))
    change -top P ≤ P.v a ∧ P.v a ≤ top P at hh
    simp only [q,Pi.sub_apply,Pi.smul_apply,point,Pi.single_eq_of_ne h,smul_zero,sub_zero]
    rcases top_cases P with h'|h' <;> rw [h'] at hh <;> constructor <;> linarith
  refine ⟨q,hq,fun k ↦ ?_⟩
  rw [he,show q j = -2 by simp [q,hv,point]]
  unfold exponent
  rcases H.spectrum.enum k with ⟨a,b,(_|_)⟩|z
  · exact neg_le_neg (hb a).2
  · exact (hb a).1
  norm_num [Weights.axis]

theorem Minor.kill (hi : Minor H P i) (hx : Deg H P d X) (hd : 0 < d) :
    X (H.D.b i) = 0 := by
  obtain ⟨q,hq,hb⟩ := hi
  apply H.D.b.repr.injective
  ext j
  rw [map_zero,zero_apply]
  by_contra he
  have hh := hx.shift j i he q
  rw [hq] at hh
  linarith [hb j]

theorem Minor.project (hi : Minor H P i) (hx : Deg H P d X) (hd : d < 0) (x : V) :
    H.D.b.coord i (X x) = 0 := by
  obtain ⟨q,hq,hb⟩ := hi
  have he : (H.D.b.coord i).comp X = 0 := by
    apply H.D.b.ext
    intro j
    change entry H i j X = 0
    by_contra hz
    have hh := hx.shift i j hz q
    rw [hq] at hh
    linarith [hb j]
  exact DFunLike.congr_fun he x

def quad (X Z : Module.End ℂ V) :=
  1 + X + Z + (2:ℂ)⁻¹ • (X * X)

def gram (C : ClassicalSpace V) (X Z : Module.End ℂ V) :=
  quad X Z * quad (-C.theta X) (-C.theta Z)

theorem Minor.trivial (hi : Minor H P i) (hx : Deg H P 1 X) (hz : Deg H P 2 Z) :
    quad X Z (H.D.b i) = H.D.b i := by
  simp [quad,mul_apply_eq_comp,hi.kill hx one_pos,hi.kill hz two_pos]

theorem Minor.drop (hi : Minor H P i) (hx : Deg H P (-1) X) (hz : Deg H P (-2) Z)
    (x : V) : H.D.b.coord i (quad X Z x) = H.D.b.coord i x := by
  simp only [quad,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    map_add,map_smul,hi.project hx (by norm_num),hi.project hz (by norm_num),add_zero,smul_zero]
  rfl

theorem quad_exp [FiniteDimensional ℂ V] (hx : Deg H P 1 X) (hz : Deg H P 2 Z) :
    ex (matrices C) (X+Z) = quad X Z := by
  have hb : top P ≤ 2 := by rcases top_cases P with h|h <;> rw [h]; norm_num
  have hy : (X+Z)*(X+Z) = X*X := by
    rw [add_mul,mul_add,mul_add,(hx.mul hz).small (by linarith),
      (hz.mul hx).small (by linarith),(hz.mul hz).small (by linarith),add_zero,add_zero,add_zero]
  have hc : (X+Z)^3 = 0 := by
    rw [pow_succ,sq,hy,mul_add,((hx.mul hx).mul hx).small (by linarith),
      ((hx.mul hx).mul hz).small (by linarith),add_zero]
  rw [exp_square _ hc,hy,quad,← add_assoc 1 X Z]

end BMSZ.Analysis.Positive.ClassicalRoots.Native
