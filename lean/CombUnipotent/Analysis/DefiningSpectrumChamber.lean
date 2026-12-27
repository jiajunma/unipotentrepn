import CombUnipotent.Analysis.DefiningSpectrumRank
import CombUnipotent.Analysis.DefiningSpectrumPad

/-! # Cartan parameters in the closed chamber for all defining signatures -/

noncomputable section
namespace BMSZ.ClassicalSpace
open Analysis

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {n : ℕ} {a : C.realGroup}

namespace PositiveDiagonal
variable (D : PositiveDiagonal a n) (ha : C.inverter * a * C.inverter⁻¹ = a⁻¹)
  (R : RootDensity.Signature) (hf : R.Fits C)

include D hf in
theorem dimension : n = 2 * R.copies * R.rank + R.zeroWeights := by
  have hdim : n = R.dim := by
    have h := C.gradingSignature_sum
    rw [hf.signature,Module.finrank_eq_card_basis D.b,Fintype.card_fin] at h
    exact h.symm
  rw [RootDensity.Signature.zeroWeights, Nat.add_sub_of_le R.weight_bound, hdim]

include ha hf in
theorem ordered :
    ∃ t : Analysis.Coord R.rank, Antitone t ∧ (∀ i, 0 ≤ t i) ∧
      Nonempty (Weights.Spectrum R.copies R.zeroWeights t D.d) := by
  have hd (r : ℝ) : R.copies ∣ Fintype.card {i // D.d i = r} := by
    rcases R.copies_cases with h|h
    · rw [h]; exact one_dvd _
    · rw [h]; exact even_iff_two_dvd.mp (D.quaternionic (hf.quaternionic h) r)
  obtain ⟨S⟩ := Weights.slots_of_pairs D.pos (D.paired ha) hd
  refine S.ordered ?_ (D.dimension R hf)
  have h := S.le_expanding.trans (D.expanding_bound ha)
  rw [hf.signature] at h
  rw [R.rank_eq_div]
  exact (Nat.le_div_iff_mul_le (by rcases R.copies_cases with h'|h' <;> omega)).mpr h

include ha hf in
theorem spectrum :
    ∃ t ∈ R.chamber, Nonempty (Weights.Spectrum R.copies R.zeroWeights t D.d) := by
  obtain ⟨t,ht,h₀,hs⟩ := D.ordered ha R hf
  exact ⟨t,⟨fun i j h ↦ by rw [abs_of_nonneg (h₀ j)]; exact ht h.le,
    fun i ↦ Or.inl (h₀ i)⟩,hs⟩

end PositiveDiagonal

/-- A chamber parameter and positive defining spectrum at the endpoint
of the polar path. The matrix model identifies the full linear group. -/
theorem MatrixModel.chamber {G : Type*} [Group G] [TopologicalSpace G]
    (M : C.MatrixModel G) (R : RootDensity.Signature) (hf : R.Fits C) (g : G) :
    ∃ (k : M.compact) (b : ℝ → G), g = (k:G) * b 1 ∧ b 0 = 1 ∧
      (∀ s, (M.L:G) * b s * (M.L:G)⁻¹ = (b s)⁻¹) ∧ Continuous b ∧
      ∃ (D : PositiveDiagonal (M.rep (b 1)) (Module.finrank ℂ V)) (t : Analysis.Coord R.rank),
        t ∈ R.chamber ∧ Nonempty (Weights.Spectrum R.copies R.zeroWeights t D.d) := by
  obtain ⟨k,b,hg,h₀,hi,hd,hc⟩ := M.radial g
  obtain ⟨D⟩ := hd 1
  refine ⟨k,b,hg,h₀,hi,hc,D,D.spectrum ?_ R hf⟩
  rw [← M.rep_L, ← map_inv, ← map_mul, ← map_mul, hi, map_inv]

end BMSZ.ClassicalSpace
