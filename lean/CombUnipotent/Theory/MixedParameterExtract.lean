import CombUnipotent.Theory.MixedParameterScalar

/-! # Reading each intertwining matrix entry on a model line -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Scalar
open Module LinearMap Matrix ClassicalSpace
variable {K U ι : Type} [DivisionRing K] [AddCommGroup U] [Module ℂ U] [Fintype ι] [DecidableEq ι]
  {J : U →ₗ⋆[ℂ] U} (d : Scalar K J)


def entry (f : Module.End ℂ (ι → U)) (i j : ι) : Module.End ℂ U :=
  (LinearMap.proj i).comp (f.comp (LinearMap.single ℂ (fun _ : ι ↦ U) j))

omit [Fintype ι] in
theorem entry_apply (f : Module.End ℂ (ι → U)) (i j : ι) (x : U) :
    entry f i j x = f (Pi.single j x) i := rfl

theorem entry_matrix (A : Matrix ι ι K) (i j : ι) : entry (d.matrix A) i j = d.act (A i j) := by
  apply LinearMap.ext
  intro x
  rw [entry_apply,apply,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro l _ hn
    rw [Pi.single_eq_of_ne hn,map_zero]
  · simp

theorem faithful_matrix : Function.Injective (d.matrix (ι := ι)) := by
  intro A B h
  ext i j
  apply d.faithful
  rw [← d.entry_matrix,← d.entry_matrix,h]

omit [Fintype ι] in
theorem entry_commutes (f : Module.End ℂ (ι → U)) (hf : Intertwines (space ι J) (space ι J) f)
    (i j : ι) : Intertwines J J (entry f i j) := by
  intro x
  have hv : space ι J (Pi.single j x) = Pi.single j (J x) := by
    funext l
    change J ((Pi.single j x : ι → U) l) = _
    simp only [Pi.single_apply]
    split <;> simp
  have he := hf (Pi.single j x)
  rw [hv] at he
  exact congrFun he i

theorem exhaustive_matrix (f : Module.End ℂ (ι → U))
    (hf : Intertwines (space ι J) (space ι J) f) : ∃ A : Matrix ι ι K, d.matrix A = f := by
  choose a ha using fun i j ↦ d.exhaustive _ (entry_commutes f hf i j)
  refine ⟨Matrix.of a,?_⟩
  apply LinearMap.ext
  intro x
  funext i
  rw [apply]
  simp only [Matrix.of_apply,ha,entry_apply]
  let t : (ι → U) →ₗ[ℂ] U := LinearMap.proj i
  change ∑ j, t (f (Pi.single j (x j))) = f x i
  rw [← map_sum,← map_sum,Finset.univ_sum_single]
  rfl

end Scalar

end BMSZ.Theory.MixedParameter
