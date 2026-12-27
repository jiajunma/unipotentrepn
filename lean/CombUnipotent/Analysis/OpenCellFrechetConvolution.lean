import CombUnipotent.Analysis.OpenCellFrechetApplication

/-!
# Vector convolutions in Lemma 7.8

Compactly supported continuous kernels define actual vector integrals.
Weak factorization is equivalent to factorization by these convolutions.
The Dixmier–Malliavin theorem itself is a representation-theoretic input.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Frechet
open MeasureTheory

variable {H U : Type*} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  [SecondCountableTopology H] {μ : Measure H} [IsFiniteMeasureOnCompacts μ]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  [PolynormableSpace ℂ U] [TopologicalSpace.PseudoMetrizableSpace U]
  {test : Set (H → ℂ)} {act : H → U → U}

omit [IsUniformAddGroup U] in
theorem compact_summable (ht : ∀ f ∈ test, Continuous f ∧ HasCompactSupport f)
    (ha : ∀ v, Continuous (fun h ↦ act h v)) {f} (hf : f ∈ test) (v : U) :
    SummableIn μ (fun h ↦ f h • act h v) :=
  SummableIn.of_compact ((ht _ hf).1.smul (ha v)) (ht _ hf).2.smul_right

variable [CompleteSpace U] [SigmaFinite μ]

def convolve (μ : Measure H) [IsFiniteMeasureOnCompacts μ] [SigmaFinite μ]
    (ht : ∀ f ∈ test, Continuous f ∧ HasCompactSupport f)
    (ha : ∀ v, Continuous (fun h ↦ act h v)) {f} (hf : f ∈ test) (v : U) : U :=
  (compact_summable (μ := μ) ht ha hf v).integral

theorem convolve_apply (ht : ∀ f ∈ test, Continuous f ∧ HasCompactSupport f)
    (ha : ∀ v, Continuous (fun h ↦ act h v)) {f} (hf : f ∈ test) (v : U)
    (L : U →L[ℂ] ℂ) :
    Integrable (fun h ↦ f h * L (act h v)) μ ∧
      L (convolve μ ht ha hf v) = ∫ h, f h * L (act h v) ∂μ := by
  have he := (compact_summable (μ := μ) ht ha hf v).represents L
  simp only [map_smul,smul_eq_mul] at he
  exact he

/-- The usual vector form supplies precisely the factorization hypothesis
in the open-cell smoothing theorem. -/
theorem factorization_iff [T2Space U]
    (ht : ∀ f ∈ test, Continuous f ∧ HasCompactSupport f)
    (ha : ∀ v, Continuous (fun h ↦ act h v)) :
    Factorization μ test act ↔
      ∀ u : U, ∃ (n : ℕ) (f : Fin n → H → ℂ) (v : Fin n → U)
        (hf : ∀ i, f i ∈ test), u = ∑ i, convolve μ ht ha (hf i) (v i) := by
  constructor
  · intro h u
    obtain ⟨n,f,v,hf,hu⟩ := h u
    refine ⟨n,f,v,hf,?_⟩
    by_contra hn
    obtain ⟨p,hp⟩ := (PolynormableSpace.withSeminorms ℂ U).separating_of_T1 _
      (sub_ne_zero.mpr hn)
    obtain ⟨L,_,he⟩ := norming p.prop (u - ∑ i, convolve μ ht ha (hf i) (v i))
    have hh : L u = L (∑ i, convolve μ ht ha (hf i) (v i)) := by
      rw [map_sum,hu]
      exact Finset.sum_congr rfl fun i _ ↦ (convolve_apply ht ha (hf i) (v i) L).2.symm
    apply hp
    rw [← he,map_sub,hh,sub_self,norm_zero]
  · intro h u
    obtain ⟨n,f,v,hf,hu⟩ := h u
    refine ⟨n,f,v,hf,fun L ↦ ?_⟩
    rw [hu,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (convolve_apply ht ha (hf i) (v i) L).2

end BMSZ.Analysis.OpenCell.Frechet
