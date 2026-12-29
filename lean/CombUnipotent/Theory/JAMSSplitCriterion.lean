import CombUnipotent.Theory.JAMSBoundaryForm
import CombUnipotent.Theory.JAMSBoundaryHilbert
import CombUnipotent.Theory.JAMSSplitCasimir

/-! # Applying the boundary form and the invariant norm to one split action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo

open Analysis InducedUnitary UnitaryLift
open scoped Real

variable {G : Type} [Group G] [TopologicalSpace G] (X : Action G)

/-- The category estimate supplies one exponent for all vectors paired
with the same continuous linear functional. -/
theorem shift_growth {m : G → Mat 2} (a : ℝ → G)
    (hg : Symplectic.RadialGrowth.Uniform (height m) (operators X))
    (ha : ∀ t, 0 ≤ t → height m (a t) ≤ 5 * Real.exp t)
    (l : X.V →L[ℂ] ℂ) :
    ∃ c : ℝ, ∀ v, ExpBound c (shifted (fun t ↦ operators X (a t)) l v) := by
  let p : Seminorm ℂ X.V := (normSeminorm ℂ ℂ).comp l.toLinearMap
  have hp : Continuous p := l.continuous.norm
  obtain ⟨k, q, _, h⟩ := hg p hp
  refine ⟨(k : ℝ) + 1, fun v ↦ ⟨5 ^ k * q v,
    mul_nonneg (by positivity) (apply_nonneg q v), ?_⟩⟩
  intro t ht
  have hx : 0 ≤ height m (a t) :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [shifted, radial_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact shift_polynomial _ _ _ _ _ hx (norm_nonneg _) (apply_nonneg q v) (ha t ht) (h (a t) v)

variable [IsTopologicalGroup G] (k a u : ℝ → G) (H K E F : Module.End ℂ X.V)

theorem coefficient_equations (ho : ∀ v, Continuous fun g ↦ X.act g v)
    (hk : Continuous k) (hu : Continuous u)
    (hK : WeakFlow (fun t ↦ operators X (k t)) K)
    (hF : WeakFlow (fun t ↦ operators X (u t)) F)
    (had : ∀ v s t, let w := X.act (k t) (X.act (u s) v)
      X.act (k t) (X.act (u s) (F v)) =
        ((Real.sin t * Real.cos t : ℝ) : ℂ) • H w -
        ((Real.sin t ^ 2 : ℝ) : ℂ) • K w +
        ((Real.cos t ^ 2 - Real.sin t ^ 2 : ℝ) : ℂ) • F w)
    (l : X.V →L[ℂ] ℂ) : CoefficientEquations X k u H K F l := by
  refine ⟨?_, fun v t ↦ weak_left hK v l t,
    fun v s t ↦ weak_right hF v (l.comp (operators X (k t))) s, had⟩
  intro v
  have hc : Continuous (fun p : ℝ × ℝ ↦ k p.2 * u p.1) :=
    (hk.comp continuous_snd).mul (hu.comp continuous_fst)
  have h : Continuous (fun p : ℝ × ℝ ↦ l (X.act (k p.2 * u p.1) v)) :=
    l.continuous.comp ((ho v).comp hc)
  simp only [map_mul, Module.End.mul_apply] at h
  exact h

/-- The finite translate condition is on the given group. The boundary
functional and the norm are both constructed on its original space. -/
theorem unitary_of_split {I : Type} [Fintype I] (r : I → G) {m : G → Mat 2}
    {d : Family.linear.U 2 →ₐ[ℂ] Module.End ℂ X.V}
    (hs : X.Simple) (hc : TypeACW m X d)
    (hk : OpenCell.Compact.Direction k) (hu : OpenCell.Compact.Direction u)
    (hp : Function.Periodic k (2 * π))
    (hK : WeakFlow (fun t ↦ operators X (k t)) K)
    (hH : WeakFlow (fun t ↦ operators X (a t)) H)
    (hr : RootIdentities (fun t ↦ operators X (a t)) H K E F)
    (ha : ∀ t, 0 ≤ t → height m (a t) ≤ 5 * Real.exp t)
    (he : ∀ l, CoefficientEquations X k u H K F l)
    (ht : FiniteTranslates X (Subgroup.closure (Set.range k ∪ Set.range u)) r) :
    Unitarizable X := by
  obtain ⟨h₁, h₂, h₃, ho, _, hg, _⟩ := hc
  obtain ⟨L, hn, hf, hh, _⟩ :=
    boundary_form X hs.1 h₃ ho k hk.cont hk.zero hk.add hp a H K E F hK hH hr
      (shift_growth X a hg ha)
  let : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
  obtain ⟨i, hi, hi'⟩ := rotation_lift k hk.cont hk.zero hk.add hp
  exact unitary_of_coefficient X k u H K F L r hs hk.zero hu.zero hk.add hp
    (fun t ↦ i (.ofAdd t)) hi' (rotation_joint X h₃ i (fun v ↦ (ho v).comp hi))
    ht (he L) hh hf hn

end BMSZ.Theory.Paper.JAMS.RankTwo
