import CombUnipotent.Analysis.SphericalRootsVariation

/-! # A compact maximum commutes with the reference generator -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  {t q : Coord R.rank}

open LinearMap

theorem commutator_real (hx : X ∈ real C) (hy : Y ∈ real C) : X * Y - Y * X ∈ real C := by
  refine ⟨C.lie_mem_g hx.1 hy.1,?_⟩
  intro x
  change C.J (X (Y x) - Y (X x)) = X (Y (C.J x)) - Y (X (C.J x))
  rw [map_sub,hx.2 _,hy.2 _,hy.2 _,hx.2 _]

theorem commutator_fixed (hx : X ∈ noncompact C) (hy : Y ∈ noncompact C) :
    C.theta (X * Y - Y * X) = X * Y - Y * X := by
  rw [map_sub,C.theta_mul,C.theta_mul,hx.2,hy.2,neg_mul_neg,neg_mul_neg]

theorem pair_commutator (hy : Y ∈ noncompact C) (hz : C.theta Z = Z) :
    hs C R Y (X * Z - Z * X) = hs C R Z (X * Y - Y * X) := by
  rw [hs_apply,hs_apply,hz,hy.2,neg_mul,map_neg,Complex.neg_re,neg_neg]
  rw [mul_sub,mul_sub,map_sub,map_sub,trace_mul_comm ℂ Y (Z*X),
    trace_mul_comm ℂ Y (X*Z),mul_assoc,mul_assoc,trace_mul_comm ℂ X (Z*Y),mul_assoc]
  simp [sub_eq_add_neg]

variable [FiniteDimensional ℂ V]

def pairing (R : Signature) (Y : Module.End ℂ V) (C : ClassicalSpace V) : Mat V →L[ℝ] ℝ :=
  ((hs C R Y).comp (matrices C).symm.toLinearMap).toContinuousLinearMap

theorem pairing_mat (X Y : Module.End ℂ V) :
    pairing R Y C (matrices C X) = hs C R Y X := by
  change hs C R Y ((matrices C).symm (matrices C X)) = _
  rw [AlgEquiv.symm_apply_apply]

def Critical (R : Signature) (U X : Module.End ℂ V) :=
  ∀ (Z : Module.End ℂ V) (hZ : Z ∈ real C) (ht : C.theta Z = Z) (s : ℝ),
    hs C R U (turn M (arc M hZ ht s) X) ≤ hs C R U X

variable {M}

theorem Critical.commutes (hf : Critical M R Y X) (hx : X ∈ noncompact C) (hy : Y ∈ noncompact C) :
    X * Y - Y * X = 0 := by
  let Z := X*Y - Y*X
  have hZ : Z ∈ real C := commutator_real hx.1 hy.1
  have ht : C.theta Z = Z := commutator_fixed hx hy
  have hd : HasDerivAt (fun s ↦ hs C R Y (turn M (arc M hZ ht s) X)) (hs C R Z Z) 0 := by
    have h := (pairing R Y C).hasFDerivAt.comp_hasDerivAt 0 (turn_derivative M hZ ht X)
    have hh : hs C R Z Z = pairing R Y C (matrices C (X * Z - Z * X)) := by
      rw [pairing_mat,pair_commutator hy ht]
    rw [hh]
    simp only [Function.comp_def,pairing_mat] at h
    exact h
  have hm : IsLocalMax (fun s ↦ hs C R Y (turn M (arc M hZ ht s) X)) 0 := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    simp only [arc_zero,turn_one]
    exact hf Z hZ ht s
  by_contra hn
  exact (hs_pos R hZ hn).ne' (hm.hasDerivAt_eq_zero hd)

variable [IsTopologicalGroup G] (hn : M.Native)

include hn in
theorem turn_cont (X : Module.End ℂ V) :
    Continuous (fun k : M.compact ↦ matrices C (turn M k X)) := by
  simp only [turn_mat]
  exact (((mat_cont M hn).comp continuous_subtypeVal.inv).mul continuous_const).mul
    ((mat_cont M hn).comp continuous_subtypeVal)

theorem maximizer (h : Matched C R) (hn : M.Native) (U : Module.End ℂ V)
    {S : Set G} (hc : IsClopen S) (hne : S.Nonempty) :
    ∃ k : M.compact, (k:G) ∈ S ∧ Critical M R U (turn M k U) := by
  have : CompactSpace M.compact := isCompact_iff_compactSpace.mp (hn.compact R h.fits)
  obtain ⟨l,hl⟩ := meets h hn S hc hne
  have hf : Continuous (fun k : M.compact ↦ hs C R U (turn M k U)) := by
    simpa only [Function.comp_def,pairing_mat] using
      (pairing R U C).continuous.comp (turn_cont hn U)
  obtain ⟨k,hk,hf⟩ := (hc.isClosed.preimage (show Continuous (fun k : M.compact ↦ (k:G)) from continuous_subtypeVal)).isCompact.exists_isMaxOn
    ⟨l,hl⟩ hf.continuousOn
  refine ⟨k,hk,fun Z hZ ht s ↦ ?_⟩
  have hS := hc.preimage (continuous_const (y := (k:G)) |>.mul (arc_cont M hZ ht hn))
  have hu := hS.eq_univ ⟨0,by simp only [Set.mem_preimage,Pi.mul_apply,arc_zero,mul_one]; exact hk⟩
  rw [← turn_mul,← Subgroup.coe_mul]
  have hs : (k:G) * (arc M hZ ht s:G) ∈ S :=
    Set.eq_univ_iff_forall.mp hu s
  exact hf (a := k*arc M hZ ht s) hs

end BMSZ.Analysis.Positive.ClassicalRoots.Native
