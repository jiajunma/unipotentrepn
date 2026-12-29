import CombUnipotent.Theory.JAMSSmoothA

/-! # Constructing the type A differential on the original smooth space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact
open scoped Matrix.Norms.Operator
open BMSZ.Theory
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodOscillator
open scoped ContDiff

theorem typeA_differential_exists {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T1Space G] {M : Type} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M)
    (V : Submodule ℝ M) (ht : Continuous T) (hk : {g | T g = 1}.Finite) (hr : ∀ g, T g - T g⁻¹ ∈ V)
    (he : Exponentials T V) {n : ℕ} {m : G → Mat n} (r : M →ₗ[ℝ] Mat n) (hm : ∀ g, m g = r (T g))
    (hrm : ∀ x y, r (x * y) = r x * r y) (hp : Function.Bijective (fun p : V × V ↦ r p.1.val +
    Complex.I • r p.2.val)) {X : Action G} (h : SmoothA X) :
    ∃! D : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V, Differentiates m X D := by
  letI : PolynormableSpace ℂ X.V := h.1
  letI : FirstCountableTopology X.V := h.2.1
  have hw : ∀ c : ℝ → G, Direction c → ∃ D : X.V →L[ℂ] X.V, PathOperator X c D :=
    fun c hc ↦ path_operator_exists (X := X) h.2.2.1 c (h.2.2.2.2 c hc)
  obtain ⟨d, hd⟩ := matrix_real_action (X := X) T V ht hk hr he h.2.2.2.1 hw
  exact unique_differential_of_real (m := m) (X := X) T r hm
    (typeAColumn T V hr he r) (fun x ↦ x.val) (fun x ↦ rfl)
    (typeA_column_pair T V hr he r hp)
    (typeA_column_smul T V hr he r)
    (typeA_column_bracket T V hr he r hrm)
    (fun x ↦ matrix_velocity_lift T V he ⟨x.val, x.property⟩) d hd

end BMSZ.Theory.Paper.JAMS.Family
