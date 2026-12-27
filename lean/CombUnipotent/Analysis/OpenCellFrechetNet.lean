import CombUnipotent.Analysis.OpenCellFrechet

/-!
# A net of finite vector sums with simultaneous dual estimates

Hahn–Banach gives a norming functional for each continuous seminorm and
vector. An approximation for one seminorm controls all functionals in
its polar. Taking finite suprema supplies a single net for all seminorms.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Frechet
open MeasureTheory Filter
open scoped Topology Classical

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {f : X → E} {p : Seminorm ℂ E}

/-- A strong measurability and scalar seminorm integrability criterion. -/
structure SummableIn (μ : Measure X) (f : X → E) : Prop where
  measurable : StronglyMeasurable f
  bound : ∀ p : Seminorm ℂ E, Continuous p → Integrable (fun x ↦ p (f x)) μ

/-- The seminorm attached to a continuous linear functional. -/
def testNorm (L : E →L[ℂ] ℂ) : Seminorm ℂ E := (normSeminorm ℂ ℂ).comp L.toLinearMap

theorem testNorm_apply (L : E →L[ℂ] ℂ) (x : E) : testNorm L x = ‖L x‖ := rfl

theorem testNorm_continuous (L : E →L[ℂ] ℂ) : Continuous (testNorm L) :=
  L.continuous.norm

theorem SummableIn.scalar (h : SummableIn μ f) (L : E →L[ℂ] ℂ) :
    Integrable (fun x ↦ L (f x)) μ :=
  (h.bound _ (testNorm_continuous L)).mono'
    (L.continuous.comp_stronglyMeasurable h.measurable).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- A norming continuous complex functional, including vectors in the null space. -/
theorem norming [PolynormableSpace ℂ E] (hp : Continuous p) (x : E) :
    ∃ L : E →L[ℂ] ℂ, (∀ y, ‖L y‖ ≤ p y) ∧ ‖L x‖ = p x := by
  by_cases hx : x = 0
  · exact ⟨0,fun y ↦ by simp,by simp [hx]⟩
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ E x hx
  let L := (p x : ℂ) • e.symm.toLinearMap
  have hL (z : ℂ) : L (e z) = (p x : ℂ) * z := by
    simp [L]
  have h (u : Submodule.span ℂ ({x} : Set E)) : ‖L u‖ ≤ p u.val := by
    obtain ⟨z,rfl⟩ := e.surjective u
    rw [hL,norm_mul,Complex.norm_real,Real.norm_of_nonneg (apply_nonneg _ _)]
    change p x * ‖z‖ ≤ p (z • x)
    rw [map_smul_eq_mul,mul_comm]
  obtain ⟨M,he,hb⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm _ L hp h
  refine ⟨M,hb,?_⟩
  have hm : M x = p x := by
    have hh := (he (e 1)).trans (hL 1)
    change M ((1 : ℂ) • x) = (p x : ℂ) * 1 at hh
    simpa using hh
  rw [hm,Complex.norm_real,Real.norm_of_nonneg (apply_nonneg _ _)]

variable [SigmaFinite μ] [IsTopologicalAddGroup E]

theorem SummableIn.finite_approx (h : SummableIn μ f)
    (hp : Continuous p) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : SimpleFunc X E, ∀ L : E →L[ℂ] ℂ, (∀ y, ‖L y‖ ≤ p y) →
      ‖L (finiteSum μ s) - ∫ x, L (f x) ∂μ‖ < ε := by
  obtain ⟨s,hs,hi,he⟩ := simple_approx h.measurable hp (h.bound p hp) hε
  refine ⟨s,?_⟩
  intro L hL
  obtain ⟨h₁,h₂⟩ := finiteSum_apply s hs L
  rw [h₂,← integral_sub h₁ (h.scalar L)]
  apply lt_of_le_of_lt _ he
  exact norm_integral_le_of_norm_le hi (Eventually.of_forall fun x ↦ by
    rw [← map_sub]
    exact hL _)

/-- The approximating net is indexed by a finite collection of tests and an accuracy. -/
abbrev Index (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] :=
  Finset {p : Seminorm ℂ E // Continuous p} × ℕ

theorem SummableIn.net (h : SummableIn μ f) :
    ∃ s : Index E → SimpleFunc X E, ∀ p : Seminorm ℂ E, Continuous p →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ L : E →L[ℂ] ℂ, (∀ y, ‖L y‖ ≤ p y) →
        ‖L (finiteSum μ (s i)) - ∫ x, L (f x) ∂μ‖ < ε := by
  let test : {p : Seminorm ℂ E // Continuous p} → Seminorm ℂ E := Subtype.val
  have hc (i : Index E) : Continuous (⇑(i.1.sup test : Seminorm ℂ E)) :=
    Seminorm.continuous_finsetSup (fun j _ ↦ j.prop)
  choose s hs using fun i ↦ h.finite_approx (hc i) (show 0 < 1 / ((i.2 : ℝ) + 1) by positivity)
  refine ⟨s,?_⟩
  intro p hp ε hε
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))
  let q : {p : Seminorm ℂ E // Continuous p} := ⟨p,hp⟩
  filter_upwards [eventually_ge_atTop (({q},n) : Index E)] with i hi
  intro L hL
  have hq : q ∈ i.1 := Finset.singleton_subset_iff.mp hi.1
  exact (hs i L (fun y ↦ (hL y).trans (Seminorm.le_finset_sup_apply (p := test) hq))).trans
    (hn i.2 hi.2)

end BMSZ.Analysis.OpenCell.Frechet
