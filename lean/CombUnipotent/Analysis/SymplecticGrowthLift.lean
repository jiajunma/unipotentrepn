import CombUnipotent.Analysis.SymplecticGrowthTensor
import CombUnipotent.Analysis.SymplecticCycles
import CombUnipotent.Analysis.StarCompactTwist

/-! # Moderate growth of integral and full lifts with the actual Cartan weight -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

namespace RadialGrowth
open scoped NNReal


open StarExact StarExact.IntegralTests
attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {S R : Signature} {t : G → Coord S.rank} {r : H → Coord R.rank}
  {X : Defining S t} {Y : Defining R r} {l : ℕ} {A : Oscillator (G × H) l}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

theorem on_full (D : DualPair X Y A) (hd : R.kind = S.kind.dual)
    (π : H →* (E →L[ℂ] E)) : Moderate (weight t) (full A π) :=
  ((oscillator D hd).right_tensor (fun _ ↦ Real.exp_pos _) E).transfer
    (differences A π).mkQL (differences A π).mkQ_surjective (fun _ _ ↦ rfl)

variable [MeasurableSpace H] {dh : Measure H}
  {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))}
  {b : ℝ} {Φ : H → Pairing E V}
  (I : MatrixIntegral dh Φ (fun h ↦ A.coeff (1,h)) p q b)

theorem on_integral (D : DualPair X Y A) (hd : R.kind = S.kind.dual) :
    Moderate (weight t) ((target A).onQuotient I) :=
  ((oscillator D hd).right_tensor (fun _ ↦ Real.exp_pos _) E).transfer
    I.form.ker.mkQL I.form.ker.mkQ_surjective (fun _ _ ↦ rfl)

omit [PolynormableSpace ℂ E] [IsTopologicalAddGroup E] [TopologicalSpace G] in
theorem twist [ContinuousConstSMul ℂ E] {σ : G → E →L[ℂ] E}
    {w : G → ℝ} (h : Moderate w σ) (χ : G →* ℂ) (hχ : ∀ g, ‖χ g‖ = 1) :
    Moderate w (weighted χ σ) := by
  intro x p hp
  obtain ⟨k,c,hc⟩ := h x p hp
  refine ⟨k,c,fun g ↦ ?_⟩
  change p (χ g • σ g x) ≤ _
  rw [map_smul_eq_mul,hχ,one_mul]
  exact hc g

end RadialGrowth
end BMSZ.Analysis.Symplectic
