import CombUnipotent.LeviExtension.FibreMap
import CombUnipotent.Analysis.IntegralCycleReflectionReading

/-! # Fibre ranks under a graded surjection -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
open BMSZ.Analysis.SectionTen BMSZ.Theory.LeviExtension
open Module BMSZ.Orbit BMSZ.Analysis.SectionTen.Moment
open scoped Classical

variable {V E F : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module (Poly V) E] [Module ℂ E] [IsScalarTower ℂ (Poly V) E]
  [AddCommGroup F] [Module (Poly V) F] [Module ℂ F] [IsScalarTower ℂ (Poly V) F]

omit [Module ℂ E] [IsScalarTower ℂ (Poly V) E] [Module ℂ F] [IsScalarTower ℂ (Poly V) F] in
/-- The map on each ideal power stays onto after passage to a fibre. -/
theorem layer_surjection (f : E →ₗ[Poly V] F) (hf : Function.Surjective f)
    (I : Ideal (Poly V)) (n : ℕ) (x : Module.End ℂ V) :
    Function.Surjective (fibre_map (power_restriction f I n) (Moment.point x).asIdeal) := by
  have he : (power E I n).map f = power F I n := by
    rw [power,power,Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr hf]
  intro z
  obtain ⟨y,rfl⟩ := (multiple (power F I n) (Moment.point x).asIdeal).mkQ_surjective z
  have hy : y.val ∈ (power E I n).map f := he.symm ▸ y.prop
  obtain ⟨u,hu,h⟩ := hy
  have h' : power_restriction f I n ⟨u,hu⟩ = y := Subtype.ext h
  refine ⟨(multiple (power E I n) (Moment.point x).asIdeal).mkQ ⟨u,hu⟩,?_⟩
  rw [fibre_map_mk,h']

/-- Rank inequalities for a quotient at a common ideal cutoff.
Finiteness is needed only on the source layers. -/
theorem weak_le [IsNoetherian (Poly V) E] {ys : DualPart} (O : OrbitRanks V ys)
    (f : E →ₗ[Poly V] F) (hf : Function.Surjective f) (n : ℕ) :
    O.weak F n ≤ O.weak E n := by
  unfold OrbitRanks.weak
  refine Finset.sum_le_sum fun j hj ↦ Finsupp.single_le_single.mpr ?_
  refine Finset.sum_le_sum fun k _ ↦ Int.ofNat_le.mpr ?_
  rw [fibre_rank E (O.vanish j hj),fibre_rank F (O.vanish j hj)]
  have : Module.Finite (Poly V) (power E O.ideal k) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  have := finite_fibre (power E O.ideal k) (O.matrix j)
  let q := fibre_map (power_restriction f O.ideal k) (Moment.point (O.matrix j)).asIdeal
  have h : Function.Surjective (q.restrictScalars ℂ) := layer_surjection f hf _ _ _
  exact LinearMap.finrank_le_finrank_of_surjective h

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Quotients
