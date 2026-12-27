import CombUnipotent.Analysis.SphericalRootsCritical

/-! # Testing compact maxima along an individual root -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  {t q : Coord R.rank}

variable [FiniteDimensional ℂ V] (hZ : Z ∈ real C) (ht : C.theta Z = Z)

theorem arc_static (he : X*Z = Z*X) (s : ℝ) : turn M (arc M hZ ht s) X = X := by
  apply (matrices C).injective
  have ha : Commute (matrices C X) (s • matrices C Z) := by
    rw [Commute,SemiconjBy,mul_smul_comm,smul_mul_assoc,← map_mul,← map_mul,he]
  have hb : matrices C X * mat M (arc M hZ ht s) = mat M (arc M hZ ht s) * matrices C X := by
    rw [arc_mat]
    exact ha.exp_right.eq
  rw [turn_mat,mul_assoc,hb,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem arc_mobile (he : X * Z ≠ Z * X) : ∃ s : ℝ, turn M (arc M hZ ht s) X ≠ X := by
  by_contra! ha
  have hd := turn_derivative M hZ ht X
  simp only [ha] at hd
  have hz := hd.unique (hasDerivAt_const (0:ℝ) (matrices C X))
  exact he (sub_eq_zero.mp ((matrices C).injective (hz.trans (map_zero _).symm)))

theorem decrease (R : Signature) (k : M.compact) (hx : X ∈ real C)
    (he : turn M k X ≠ X) : hs C R X (turn M k X) < hs C R X X := by
  have hh := hs_pos R ((real C).sub_mem (turn_real M k hx) hx) (sub_ne_zero.mpr he)
  simp only [map_sub,LinearMap.sub_apply,turn_metric] at hh
  rw [hs_symm (turn M k X)] at hh
  linarith

variable {M hZ ht}

theorem Critical.sign (hf : Critical M R X Y) (hx : X ∈ real C)
    (hZ : Z ∈ real C) (ht : C.theta Z = Z) (hne : X * Z ≠ Z * X)
    (c : ℝ) (hc : (Y - c • X) * Z = Z * (Y - c • X)) : 0 ≤ c := by
  obtain ⟨s,hs⟩ := arc_mobile M hZ ht hne
  have hh := hf Z hZ ht s
  have hd := decrease M R _ hx hs
  have ha := arc_static M hZ ht hc s
  have ha' : turn M (arc M hZ ht s) (Y - c • X) =
      turn M (arc M hZ ht s) Y - c • turn M (arc M hZ ht s) X := by
    rw [map_sub]
    exact congrArg (turn M (arc M hZ ht s) Y - ·)
      ((turn M (arc M hZ ht s)).toLinearMap.map_smul_of_tower c X)
  rw [ha'] at ha
  have hb := congrArg (Lie.hs C R X) ha
  rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hb
  by_contra! hn
  linarith [mul_lt_mul_of_neg_left hd hn]

omit [FiniteDimensional ℂ V] in
theorem plus_eq (U : Lie.Positive H) (a : R.Positive) (t) :
    bracket H t (U.e a + C.theta (U.e a)) =
      R.rootVal t a • (U.e a - C.theta (U.e a)) := by
  rw [map_add,(U.acts a).bracket_eq,(U.theta_acts a).bracket_eq]
  simp only [Complex.ofReal_neg,neg_smul,← sub_eq_add_neg,← smul_sub]
  exact IsScalarTower.algebraMap_smul ℂ (R.rootVal t a) (U.e a - C.theta (U.e a))

theorem Critical.positive (hf : Critical M R (gen H q) (gen H t)) (U : Lie.Positive H)
    (a : R.Positive) (hq : 0 < R.rootVal q a) : 0 ≤ R.rootVal t a := by
  let Z := U.e a + C.theta (U.e a)
  have hZ : Z ∈ real C := (real C).add_mem (U.mem a) (theta_real (U.mem a))
  have hz : C.theta Z = Z := by rw [show Z = _ from rfl,map_add,C.theta_sq,add_comm]
  have hn : gen H q * Z ≠ Z * gen H q := by
    intro he
    have hb : bracket H q Z = 0 := sub_eq_zero.mpr he.symm
    have h0 := (smul_eq_zero.mp ((plus_eq U a q).symm.trans hb)).resolve_left hq.ne'
    have he' := sub_eq_zero.mp h0
    have hv := (U.theta_acts a).bracket_eq q
    rw [← he',(U.acts a).bracket_eq] at hv
    have heq := smul_left_injective ℂ (U.indep.ne_zero a) hv
    exact hq.ne' (by linarith [Complex.ofReal_injective heq])
  let c := R.rootVal t a / R.rootVal q a
  have he : bracket H t Z = c • bracket H q Z := by
    unfold Z
    rw [plus_eq,plus_eq,smul_smul,show c * R.rootVal q a = _ from div_mul_cancel₀ _ hq.ne']
  have hs : 0 ≤ c := by
    apply hf.sign (gen_real H q) hZ hz hn
    change Z * gen H t - gen H t * Z = c • (Z * gen H q - gen H q * Z) at he
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
    rw [smul_sub] at he
    linear_combination (norm := abel) -he
  simpa only [zero_mul] using (le_div_iff₀ hq).mp hs


end BMSZ.Analysis.Positive.ClassicalRoots.Native
