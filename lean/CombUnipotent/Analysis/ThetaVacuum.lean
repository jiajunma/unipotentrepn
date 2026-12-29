import CombUnipotent.Howe.Average
import CombUnipotent.Analysis.IntegralTenPerpendicular

/-!
# A cyclic vector and its compact character in a positive representation

A closed invariant subspace missing the cyclic vector has zero projection
on its compact character. Positivity and cyclicity then force it to vanish.
The argument uses the given Fréchet topology throughout.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
open MeasureTheory BMSZ.Howe OpenCell.Frechet BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsFiniteMeasure dk] [dk.IsMulLeftInvariant]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {r : K →* (E →L[ℂ] E)} {χ : K →* ℂ} {v : E}

/-- Test multiplicity on closed vector subspaces containing the character
differences. This also applies when the cyclic vector maps to zero. -/
def Unique {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (r : K →* (V →L[ℂ] V)) (χ : K →* ℂ) (v : V) : Prop :=
  ∀ U : Submodule ℂ V, IsClosed (U : Set V) → v ∈ U →
    (∀ k x, r k x - χ k • x ∈ U) → U = ⊤

include dk in
theorem project (hc : Continuous χ) (hr : ∀ x, Continuous fun k ↦ r k x)
    (hv : ∀ k, r k v = χ k • v) (hu : Unique r χ v) :
    ∃ A : E →L[ℂ] E, (∀ x, Represents dk (fun k ↦ χ k • r k⁻¹ x) (A x)) ∧
      ∀ x, A x ∈ Submodule.span ℂ {v} := by
  obtain ⟨A, ha⟩ := compact_average dk (T := fun k ↦ r k⁻¹) hc
    (fun x ↦ (hr x).comp continuous_inv)
  refine ⟨A,ha,?_⟩
  let D := Submodule.span ℂ {v}
  have hD : IsClosed (D : Set E) := D.isClosed_of_finiteDimensional
  have he (a : K) (x : E) : A (r a x) = χ a • A x := by
    apply (ha _).unique
    intro L
    refine ⟨(ha _ L).1,?_⟩
    rw [map_smul,(ha x L).2,← integral_smul,← integral_mul_left_eq_self (μ := dk)
      (fun k ↦ L (χ k • r k⁻¹ (r a x))) a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    change χ a • L (χ k • r k⁻¹ x) = L (χ (a*k) • (r (a*k)⁻¹ * r a) x)
    rw [map_mul χ,mul_inv_rev,← map_mul r,
      inv_mul_cancel_right,mul_smul,← map_smul]
  have htop : D.comap A.toLinearMap = ⊤ := by
    apply hu _ (hD.preimage A.continuous)
    · exact represents_mem (ha v) hD fun k ↦ D.smul_mem _ (by
        rw [hv]
        exact D.smul_mem _ (Submodule.mem_span_singleton_self v))
    intro a x
    change A (r a x - χ a • x) ∈ D
    rw [map_sub,he,map_smul,sub_self]
    exact D.zero_mem
  intro x
  exact show x ∈ D.comap A.toLinearMap from htop.symm ▸ Submodule.mem_top

variable {G : Type*} [Group G] {π : G →* (E →L[ℂ] E)} {B : Form E}

/-- A vector whose translates generate in the given topology. -/
def Cyclic {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (π : G →* (V →L[ℂ] V)) (v : V) : Prop :=
  ∀ U : Submodule ℂ V, IsClosed (U : Set V) → v ∈ U →
    (∀ g x, x ∈ U → π g x ∈ U) → U = ⊤

include dk in
theorem irreducible [NeZero dk] {i : K →* G}
    (hc : Continuous χ) (hr : ∀ x, Continuous fun k ↦ π (i k) x)
    (hv : ∀ k, π (i k) v = χ k • v) (hu : Unique (π.comp i) χ v)
    (hg : Cyclic π v) (b : UnitaryForm (fun g ↦ π g) B) :
    Positive.Irreducible (fun g ↦ (π g).toLinearMap) := by
  intro U hU hs
  by_cases he : v ∈ U
  · exact Or.inr (hg U hU he hs)
  left
  obtain ⟨A,ha,hl⟩ := project dk (r := π.comp i) hc hr hv hu
  have hz (x : E) (hx : x ∈ U) : A x = 0 := by
    have hm := represents_mem (ha x) hU fun k ↦ U.smul_mem _ (hs (i k⁻¹) _ hx)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (hl x)
    by_cases h : c = 0
    · rw [← hc,h,zero_smul]
    exact (he ((U.smul_mem_iff h).mp (hc.symm ▸ hm))).elim
  have hvv : B v v ≠ 0 := by
    have hp := b.positive v fun e ↦ he (e.symm ▸ U.zero_mem)
    intro e
    rw [e] at hp
    exact lt_irrefl _ hp
  have hn (k) : χ k * conj (χ k) = 1 := by
    apply mul_right_cancel₀ hvv
    have h := b.invariant (i k) v v
    rw [hv,map_smul,map_smulₛₗ B,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at h
    rw [mul_assoc,one_mul]
    exact h
  have hp : v ∈ perpendicular B U := by
    refine mem_perpendicular.mpr fun x hx ↦ ?_
    let L : E →L[ℂ] ℂ :=
      ⟨B v,b.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have e (k : K) : L (χ k • (π.comp i) k⁻¹ x) = B v x := by
      have h := b.invariant (i k) v (π (i k⁻¹) x)
      change B (π (i k) v) ((π (i k) * π (i k⁻¹)) x) = _ at h
      rw [← map_mul π,← map_mul i,mul_inv_cancel,map_one i,map_one π,hv] at h
      change B v (χ k • π (i k⁻¹) x) = _
      rw [map_smul,← h,map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
        ← mul_assoc,hn,one_mul]
      rfl
    have h := (ha x L).2
    simp only [hz x hx,map_zero,e,integral_const] at h
    have hh : B v x = 0 := (smul_eq_zero.mp h.symm).resolve_left measureReal_univ_pos.ne'
    rw [← b.hermitian,hh,map_zero]
  have ht := hg _ (closed_perpendicular b U) hp (stable_perpendicular b U hs)
  exact eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot ℂ).mpr
    (disjoint_perpendicular b U hx (ht.symm ▸ Submodule.mem_top))

end BMSZ.Analysis.SectionTen.InductionStep.VacuumCriterion
