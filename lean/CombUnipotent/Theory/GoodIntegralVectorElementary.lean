import CombUnipotent.Theory.GoodIntegralVectorLeft

/-! # Evaluation of elementary tensors in the complete graph -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional.VectorGraph

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
  {D : Set (ℝ → H)} {S : Subgroup H} {θ : S → ℂ}
  {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : H →* A} {u : V → H}
  (hu : Extension.Product {d | Direction d} u)
  (c : Extension.MatrixFrame B u) (hc : Continuous B)
  (hd : CompactJet.Detects D)
  {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  (v : F →L[ℂ] H → ℂ)

/-- The scalar hypotheses are proved for the quotient of the full
Schwartz model. -/
def ScalarValues (θ : S → ℂ) (v : F →L[ℂ] H → ℂ) : Prop :=
  ∀ f : F, WordSmooth (v f) ∧ Equivariant S θ (v f)

include hu c hc hd in
omit [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [FirstCountableTopology E] in
theorem elementary (h : ScalarValues θ v) :
    ∃ T : E →ₗ[ℂ] F →ₗ[ℂ] graph E D S θ,
      ∀ x f y, (T x f).val [] y = v f y • x := by
  have one (x : E) (f : F) : ∃ z : graph E D S θ, ∀ y, z.val [] y = v f y • x := by
    have := FiniteDimensional.completeSpace ℝ V
    refine full hu c hc hd (f := fun y ↦ v f y • x) ?_ ?_
    · intro l X _ _ y hy hm
      have ha := Schwartz.matrix_values (h f).1 hu c hc (word_regular hc hu) hy hm
      simp only [map_smul,smul_eq_mul]
      exact ha.mul contDiff_const
    · intro s y
      have he := (h f).2 s y
      change θ s * v f _ = _ at he
      simp only [smul_smul,he]
  choose T ht using one
  let A : E →ₗ[ℂ] F →ₗ[ℂ] graph E D S θ :=
    LinearMap.mk₂ ℂ T
      (fun x y f ↦ separate _ _ fun z ↦ by
        change (T (x+y) f).val [] z = (T x f).val [] z + (T y f).val [] z
        rw [ht,ht,ht,smul_add])
      (fun c x f ↦ separate _ _ fun z ↦ by
        change (T (c • x) f).val [] z = c • (T x f).val [] z
        rw [ht,ht,smul_comm])
      (fun x f g ↦ separate _ _ fun z ↦ by
        change (T x (f+g)).val [] z = (T x f).val [] z + (T x g).val [] z
        rw [ht,ht,ht,map_add,Pi.add_apply,add_smul])
      (fun c x f ↦ separate _ _ fun z ↦ by
        change (T x (c • f)).val [] z = c • (T x f).val [] z
        rw [ht,ht,map_smul,Pi.smul_apply,smul_eq_mul,smul_smul])
  exact ⟨A,ht⟩

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
