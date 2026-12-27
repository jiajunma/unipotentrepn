import CombUnipotent.Theory.InducedUnitaryProduct

/-! # Recovering definiteness from irreducibility of the induced representation -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open scoped InnerProductSpace

variable {G H : Type} [Group G] [Group H] {K : Type*} [TopologicalSpace K]
  {X : Action H} {Y : Action G}

/-- Evaluation after a continuous fibre map, with the compact-open topology.
This map may have a kernel even when the original restrictions separate. -/
def Restriction.project (R : Restriction K X Y) (U : HilbertMap X) :
    Y.V →L[ℂ] C(K,U.E) where
  toFun x := ⟨fun k ↦ U.embed (R.eval k x),
    U.embed.continuous.comp (R.joint.comp (continuous_const.prodMk continuous_id))⟩
  map_add' x y := by
    apply ContinuousMap.ext
    intro k
    simp
  map_smul' a x := by
    apply ContinuousMap.ext
    intro k
    simp
  cont := ContinuousMap.continuous_of_continuous_uncurry _ (U.embed.continuous.comp R.joint)

theorem Restriction.project_apply (R : Restriction K X Y) (U : HilbertMap X) (x : Y.V) (k : K) :
    R.project U x k = U.embed (R.eval k x) := rfl

namespace Picture

variable [MeasurableSpace K] {dk : Measure K} (P : Picture dk X Y) (U : HilbertMap X)

theorem stable (g : G) (x : Y.V) (hx : P.project U x = 0) :
    P.project U (Y.act g x) = 0 := by
  apply ContinuousMap.ext
  intro k
  have h : U.embed (P.eval (P.κ g k) x) = 0 := DFunLike.congr_fun hx (P.κ g k)
  rw [Restriction.project_apply,P.translate,map_smul,_root_.zero_apply]
  suffices he : U.embed (X.act (P.levi g k) (P.eval (P.κ g k) x)) = 0 by rw [he,smul_zero]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [U.invariant,h,inner_zero_left]

theorem detects (hs : Y.Simple) {u : Y.V} {k : K} (hu : U.embed (P.eval k u) ≠ 0)
    {x : Y.V} (hx : x ≠ 0) : ∃ t, U.embed (P.eval t x) ≠ 0 := by
  have ht : (P.project U).ker = ⊥ := by
    rcases hs.2 _ (P.project U).isClosed_ker (P.stable U) with h|h
    · exact h
    · have he : P.project U u = 0 := Submodule.eq_top_iff'.mp h u
      exact (hu (DFunLike.congr_fun he k)).elim
  by_contra! hz
  have he : P.project U x = 0 := ContinuousMap.ext hz
  exact hx ((LinearMap.ker_eq_bot.mp ht) (he.trans (map_zero (P.project U)).symm))

variable [CompactSpace K] [OpensMeasurableSpace K] [IsFiniteMeasureOnCompacts dk]
  [dk.IsOpenPosMeasure]

/-- Two uses of positivity are kept separate. The projected section is
nonzero by simplicity, and the integral detects it by positivity on open sets. -/
theorem unitarizable_of_simple (hs : Y.Simple) {u : Y.V} {k : K}
    (hu : U.embed (P.eval k u) ≠ 0) : UnitaryLift.Unitarizable Y := by
  refine ⟨P.form U.form U.continuous_form dk,P.continuous_form U.form U.continuous_form dk,
    ?_,P.invariant U.continuous_form U.form_invariant⟩
  intro x _ hx
  obtain ⟨t,ht⟩ := P.detects U hs hu hx
  rw [one_mul,Restriction.value]
  simp only [U.val]
  have hc : Continuous (fun k ↦ ‖U.embed (P.eval k x)‖^2) := (P.project U x).continuous.norm.pow 2
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun _ ↦ sq_nonneg _)
    (x := t) (pow_ne_zero _ (norm_ne_zero_iff.mpr ht))

end Picture

end BMSZ.Theory.InducedUnitary
