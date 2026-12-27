import CombUnipotent.Analysis.SphericalRootsSteinhaus

/-! # Generic transversality from the connected components -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Model
open MeasureTheory Matrix VolumeFrame RootDensity

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}
  {C : Triangular.Chart B (w o)} (A : Model C K z)

def test (g : G) := (principal (A.rep g⁻¹)).det

def exterior (g : G) (p : Fin n → Index n z) :=
  minor ((A.rep g⁻¹)ᵀ * frame n z) p

def evaluation (g : G) : ((Fin n → Index n z) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ p, v p * ∏ i, (A.rep g⁻¹ * frame n z) (p i) i
  map_add' _ _ := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,RingHom.id_apply]

theorem coefficient (g x : G) : A.test (g*x) = A.evaluation g (A.exterior x) := by
  rw [test,_root_.mul_inv_rev,map_mul,← principal_eq]
  have e := expand ((A.rep x⁻¹)ᵀ * frame n z) (A.rep g⁻¹ * frame n z)
  rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc (A.rep x⁻¹)] at e
  exact e

variable [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G] (dg : Measure G) [dg.IsHaarMeasure]

theorem generic (hc : ∀ g : G, ∃ k : K, (k : G) ∈ connectedComponent g ∧
    Preserves (A.rep k)) : ∀ᵐ g ∂dg, A.test g ≠ 0 := by
  have ht : Continuous A.test :=
    (principal_cont.comp (A.cont.comp continuous_id'.inv)).matrix_det
  refine coefficient_null dg ht A.exterior A.evaluation A.coefficient fun g ↦ ?_
  obtain ⟨k,hk,hp⟩ := hc g
  refine ⟨k,hk,?_⟩
  have e : A.rep (k : G)⁻¹ = (A.rep k)ᵀ := by
    rw [← Matrix.one_mul (A.rep (k : G)⁻¹),← A.compact k,Matrix.mul_assoc,← map_mul,
      mul_inv_cancel,map_one,Matrix.mul_one]
  have m : A.test k = (principal (A.rep k)).det := by
    rw [test,e,show principal (A.rep k)ᵀ = (principal (A.rep k))ᵀ by rfl,det_transpose]
  rw [m]
  exact fun hf ↦ zero_ne_one (α := ℝ) (by simpa [hf] using compact_det (A.compact k) hp)

end BMSZ.Analysis.Positive.ClassicalRoots.Model
