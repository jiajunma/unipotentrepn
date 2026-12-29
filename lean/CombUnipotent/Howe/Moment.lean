import CombUnipotent.Howe.Fischer
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The polar moment maps onto the compact invariants

Evaluate a polynomial on all matrices in a compact parameter space.
Near the identity the Fischer test is strictly positive. On the dense
polar locus invariance removes the unitary factor, leaving a nonnegative
test. Thus the integral is injective on the invariant subspace. Its image
lies in that subspace by invariance of the measure on the right.
-/

noncomputable section
namespace BMSZ.Howe.Fischer
open MeasureTheory Module
open scoped InnerProductSpace ComplexConjugate

section Evaluations
variable {Z K : Type*} [MeasurableSpace K] (μ : Measure K)

def evaluation (W : Submodule ℂ (Z → ℂ)) (z : Z) : Dual ℂ W :=
  (LinearMap.proj z).comp W.subtype

theorem evaluations_span (W : Submodule ℂ (Z → ℂ)) [FiniteDimensional ℂ W] :
    Submodule.span ℂ (Set.range (evaluation W)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (evaluation W))
  have hS : S.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun u hu ↦ (show u = 0 from Subtype.ext (funext fun z ↦ ?_))
    exact (Submodule.mem_dualCoannihilator _).mp hu (evaluation W z)
      (Submodule.subset_span (Set.mem_range_self z))
  exact (Subspace.dualCoannihilator_dualAnnihilator_eq (W := S)).symm.trans
    (by rw [hS, Submodule.dualAnnihilator_bot])

/-- Pointwise integration in a finite space of scalar-valued functions. -/
theorem integral_mem {W : Submodule ℂ (Z → ℂ)} [FiniteDimensional ℂ W]
    {f : K → Z → ℂ} (h : ∀ k, f k ∈ W) (hi : ∀ z, Integrable (fun k ↦ f k z) μ) :
    (fun z ↦ ∫ k, f k z ∂μ) ∈ W := by
  let a := fun z ↦ ∫ k, f k z ∂μ
  let S := W ⊔ Submodule.span ℂ {a}
  have hs : W ≤ S := le_sup_left
  let u (k : K) : S := ⟨_, hs (h k)⟩
  let y : S := ⟨a, le_sup_right (b := Submodule.span ℂ {a})
    (Submodule.subset_span (Set.mem_singleton _))⟩
  have hl (L : Dual ℂ S) :
      Integrable (fun k ↦ L (u k)) μ ∧ L y = ∫ k, L (u k) ∂μ := by
    have hm : L ∈ Submodule.span ℂ (Set.range (evaluation S)) := by
      rw [evaluations_span]
      exact Submodule.mem_top
    induction hm using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨z, rfl⟩ := hv
      exact ⟨hi z, rfl⟩
    | zero => simp
    | add L T _ _ hL hT =>
      simp only [LinearMap.add_apply]
      exact ⟨hL.1.add hT.1, by rw [integral_add hL.1 hT.1, hL.2, hT.2]⟩
    | smul c L _ hL =>
      simp only [LinearMap.smul_apply, smul_eq_mul]
      exact ⟨hL.1.const_mul c, by rw [integral_const_mul, hL.2]⟩
  change y ∈ W.comap S.subtype
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun L hL ↦ ?_
  have hz (k) : L (u k) = 0 := (Submodule.mem_dualAnnihilator L).mp hL (u k) (h k)
  rw [(hl L).2]
  simp only [hz, integral_zero]

end Evaluations

variable {K E : Type*} [TopologicalSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  [CompactSpace K] (μ : Measure K) [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (X : K → End ℂ E) (hc : ∀ z, Continuous fun k ↦ X k z)

def moment (f : E → ℂ) : E → ℂ := fun z ↦ ∫ k, f (X k z) ∂μ

variable {d : ℕ} {f : E → ℂ}

include hc in
theorem integrable (hf : f ∈ space E d) (z : E) :
    Integrable (fun k ↦ f (X k z)) μ :=
  ((continuous hf).comp (hc z)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

include hc in
theorem moment_mem [FiniteDimensional ℂ E] (hf : f ∈ space E d) :
    moment μ X f ∈ space E d := by
  have := finite (E := E) d
  exact integral_mem μ (W := space E d) (f := fun k ↦ f ∘ X k)
    (fun k ↦ comp hf (X k)) (integrable μ X hc hf)

/-- Polar data are required only on a dense set of parameters. -/
def polarLocus (G : Set (End ℂ E)) : Set K :=
  {k | ∃ (g : End ℂ E) (_ : g ∈ G) (p r : E → E),
    (∀ z, X k z = g (p z)) ∧ ∀ u v, ⟪u, p v⟫_ℂ = ⟪r u, r v⟫_ℂ}

include hc in
theorem moment_ne_zero [μ.IsOpenPosMeasure] {G : Set (End ℂ E)}
    (h₁ : ∃ k, ∀ z, X k z = z) (hd : Dense (polarLocus X G))
    (hf : f ∈ space E d) (hG : ∀ g ∈ G, ∀ z, f (g z) = f z)
    (hn : f ≠ 0) : moment μ X f ≠ 0 := by
  obtain ⟨e, he⟩ := h₁
  obtain ⟨I, _, v, c, hpos, htest⟩ := test_pos hf hn
  let t := fun k ↦ test v c (f ∘ X k)
  have ht : Continuous t := continuous_finsetSum _ fun i _ ↦
    continuous_const.mul ((continuous hf).comp (hc (v i)))
  have hp : ∀ k, 0 ≤ (t k).re := by
    refine fun k ↦ closure_minimal ?_ (isClosed_le continuous_const ht.re) (hd k)
    rintro k ⟨g, hg, p, r, hp, hr⟩
    have h : f ∘ X k = f ∘ p := funext fun z ↦ by
      simp only [Function.comp_apply, hp, hG g hg]
    change 0 ≤ (test v c (f ∘ X k)).re
    rw [h]
    exact htest p r hr
  have h₀ : (t e).re ≠ 0 := by
    have eq : f ∘ X e = f := funext fun z ↦ by simp [he]
    exact (show 0 < (t e).re by unfold t; rw [eq]; exact hpos).ne'
  have ha : 0 < ∫ k, (t k).re ∂μ :=
    ht.re.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) hp h₀
  have eq : (∫ k, t k ∂μ) = test v c (moment μ X f) := by
    unfold t test moment
    simp only [Function.comp_apply]
    rw [integral_finsetSum _ (fun i _ ↦ (integrable μ X hc hf (v i)).const_mul _)]
    simp_rw [integral_const_mul]
  have hr : (∫ k, (t k).re ∂μ) = (∫ k, t k ∂μ).re :=
    integral_re (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  intro h
  rw [hr, eq, h] at ha
  simp [test] at ha

end BMSZ.Howe.Fischer
