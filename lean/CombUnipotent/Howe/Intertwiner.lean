import CombUnipotent.Howe.Coefficient
import CombUnipotent.Howe.Average
import CombUnipotent.Analysis.OpenCellCompactOrbits

/-!
# A compact coefficient as evaluation of an intertwiner

Fix a finite dimensional compact invariant space D and a vector v in D.
For every w, the coefficient L(k⁻¹v) acting on w is the value at v of
the average of the rank one operator x ↦ L(x) w. If w belongs to another
invariant finite dimensional space, the whole intertwiner takes values
there. This separates the analytic completion from the finite degree test.
-/

noncomputable section
namespace BMSZ.Howe
open Analysis.OpenCell.Frechet MeasureTheory Module

variable {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

def InvariantUnder (π : K →* (E →L[ℂ] E)) (D : Submodule ℂ E) : Prop :=
  ∀ k : K, ∀ x ∈ D, π k x ∈ D

namespace InvariantUnder

variable {π : K →* (E →L[ℂ] E)} {D N : Submodule ℂ E} (h : InvariantUnder π D)

def act (k : K) : End ℂ D :=
  ((π k).toLinearMap.comp D.subtype).codRestrict D fun x ↦ h k x x.prop

theorem act_mul (k a : K) (x : D) : h.act (k*a) x = h.act k (h.act a x) :=
  Subtype.ext (by change π (k*a) x = π k (π a x); rw [map_mul]; rfl)

theorem act_one (x : D) : h.act 1 x = x :=
  Subtype.ext (by change π 1 x = x.val; rw [map_one]; rfl)

def Equivariant (f : D →ₗ[ℂ] E) : Prop :=
  ∀ k x, f (h.act k x) = π k (f x)

/-- This quantifies only over maps of finite degree spaces when N is finite. -/
def Generates (v : D) (N H : Submodule ℂ E) : Prop :=
  ∀ f : D →ₗ[ℂ] E, h.Equivariant f → (∀ x, f x ∈ N) → f v ∈ H

end InvariantUnder

section Reynolds

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [MeasurableSpace K] [BorelSpace K] [CompactSpace K] [SecondCountableTopology K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  {π : K →* (E →L[ℂ] E)} (hc : ∀ x, Continuous fun k ↦ π k x)
  {D : Submodule ℂ E} [FiniteDimensional ℂ D] (h : InvariantUnder π D)

include hc in
theorem reynolds (f : D →ₗ[ℂ] E) :
    ∃ T : D →ₗ[ℂ] E, h.Equivariant T ∧
      ∀ x, Represents μ (fun k ↦ π k (f (h.act k⁻¹ x))) (T x) := by
  let F (k : K) := (π k).toLinearMap.comp (f.comp (h.act k⁻¹))
  have hs (x : D) : SummableIn μ (fun k ↦ F k x) := by
    let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    let : PseudoMetricSpace E := UniformSpace.pseudoMetricSpace E
    have c : Continuous fun k ↦ h.act k⁻¹ x :=
      ((hc x).comp continuous_inv).subtype_mk _
    exact SummableIn.of_compact ((Analysis.OpenCell.Compact.jointly hc).comp
      ((f.continuous_of_finiteDimensional.comp c).prodMk continuous_id))
      (HasCompactSupport.of_compactSpace _)
  let t (x : D) := (hs x).integral
  have ht (x : D) : Represents μ (fun k ↦ F k x) (t x) := (hs x).represents
  let T : D →ₗ[ℂ] E := {
    toFun := t
    map_add' := by
      intro x y
      apply (ht _).unique
      intro M
      simp only [map_add]
      exact ⟨(ht x M).1.add (ht y M).1, by
        rw [integral_add (ht x M).1 (ht y M).1, (ht x M).2, (ht y M).2]⟩
    map_smul' := by
      intro a x
      change t (a • x) = a • t x
      apply (ht _).unique
      intro M
      simp only [map_smul, smul_eq_mul]
      exact ⟨(ht x M).1.const_mul a, by rw [integral_const_mul, (ht x M).2]⟩ }
  refine ⟨T, ?_, ht⟩
  intro a x
  apply (ht _).unique
  intro M
  refine ⟨(ht _ M).1, ?_⟩
  change (M.comp (π a)) (t x) = _
  rw [(ht x (M.comp (π a))).2, ← integral_mul_left_eq_self (μ := μ)
    (fun k ↦ M (F k (h.act a x))) a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  change M (π a (π k (f (h.act k⁻¹ x)))) = M (π (a*k) (f (h.act (a*k)⁻¹ (h.act a x))))
  rw [← h.act_mul, mul_inv_rev, inv_mul_cancel_right, map_mul, mul_apply_eq_comp]

include hc in
theorem finite_intertwiner {N : Submodule ℂ E} [FiniteDimensional ℂ N]
    (hn : InvariantUnder π N) (f : D →ₗ[ℂ] E) (hf : ∀ x, f x ∈ N) :
    ∃ T : D →ₗ[ℂ] E, h.Equivariant T ∧ (∀ x, T x ∈ N) ∧
      ∀ x, Represents μ (fun k ↦ π k (f (h.act k⁻¹ x))) (T x) := by
  obtain ⟨T, ht, he⟩ := reynolds μ hc h f
  exact ⟨T, ht, fun x ↦ represents_mem (he x) N.isClosed_of_finiteDimensional
    fun k ↦ hn k _ (hf _), he⟩

include hc in
theorem coefficient_mem {N : Submodule ℂ E} [FiniteDimensional ℂ N]
    (hn : InvariantUnder π N) (v : D) {H : Submodule ℂ E} (hg : h.Generates v N H)
    (L : Dual ℂ E) {w z : E} (hw : w ∈ N)
    (hz : Represents μ (fun k ↦ L (π k⁻¹ v) • π k w) z) : z ∈ H := by
  let f := (L.comp D.subtype).smulRight w
  obtain ⟨T, he, ht, ha⟩ := finite_intertwiner μ hc h hn f (fun x ↦ N.smul_mem _ hw)
  have e : z = T v := hz.unique (by
    have a := ha v
    change Represents μ (fun k ↦ π k (L (π k⁻¹ v) • w)) (T v) at a
    simpa only [map_smul] using a)
  exact e.symm ▸ hg T he ht

include hc in
theorem compact_column [μ.IsMulRightInvariant] [NeZero μ]
    (v : D) (B : ℕ → Submodule ℂ E) (hb : ∀ d, FiniteDimensional ℂ (B d))
    (hi : ∀ d, InvariantUnder π (B d))
    (hd : Dense ((⨆ d, B d : Submodule ℂ E) : Set E))
    {H : Submodule ℂ E} (hclosed : IsClosed (H : Set E)) (hg : ∀ d, h.Generates v (B d) H) :
    ∃ (p : E →L[ℂ] E) (κ : K → ℂ), p v = v ∧ (∀ w, p w ∈ H) ∧ Continuous κ ∧
      Analysis.QuotientDual.FiniteKernel κ ∧
        ∀ w, Represents μ (fun k ↦ κ k • π k w) (p w) := by
  have : FiniteDimensional ℂ (orbit π v) :=
    Submodule.finiteDimensional_of_le (S₂ := D) (Submodule.span_le.mpr (by
      rintro _ ⟨k, rfl⟩
      exact h k v v.prop))
  obtain ⟨L, hL⟩ := reproducing_coefficient π v (hc v) μ
  have c := continuous_coefficient π v (hc v) L
  obtain ⟨p, hp⟩ := compact_average μ (T := fun k ↦ π k) c hc
  refine ⟨p, _, (hp v).unique (fun M ↦ ⟨(hp v M).1, by
    simpa only [map_smul, smul_eq_mul] using hL M⟩), ?_, c, finite_coefficient π v L, hp⟩
  have le : (⨆ d, B d) ≤ H.comap p.toLinearMap := by
    refine iSup_le fun d w hw ↦ ?_
    have := hb d
    exact coefficient_mem μ hc h (hi d) v (hg d) L hw (hp w)
  exact fun w ↦ closure_minimal (show ((⨆ d, B d : Submodule ℂ E) : Set E) ⊆
      p ⁻¹' (H : Set E) from le) (hclosed.preimage p.continuous) (hd w)

end Reynolds
end BMSZ.Howe
