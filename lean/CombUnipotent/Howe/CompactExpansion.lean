import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryTensor
import CombUnipotent.Howe.CompactSourceFinite

/-!
# A finite expansion in the completed projective tensor product

When the first factor has finite dimension, contraction by each dual
coordinate of a basis takes values in the complete second factor.
The original tensor is the finite sum of the resulting pure tensors.
-/

noncomputable section
namespace BMSZ.Howe.CompactSource
open Analysis Analysis.CompletedTensor
open Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair (multiply multiply_pure)
open scoped Classical ComplexConjugate

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [T2Space E]
  [FiniteDimensional ℂ E] {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ E)
  {F : Type} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [UniformContinuousConstSMul ℂ F] [PolynormableSpace ℂ F] [CompleteSpace F] [T2Space F]

def atIndex (i : ι) : CompletedTensor E F →L[ℂ] F :=
  (multiply F).comp (CompletedTensor.map
    ⟨b.coord i,(b.coord i).continuous_of_finiteDimensional⟩ (ContinuousLinearMap.id ℂ F))

omit [Fintype ι] in
theorem index_pure (i : ι) (x : E) (u : F) :
    atIndex b i (pureTensor x u) = b.repr x i • u := by
  rw [atIndex,ContinuousLinearMap.comp_apply,CompletedTensor.map_pure,multiply_pure]
  rfl

theorem expansion (z : CompletedTensor E F) :
    z = ∑ i, pureTensor (b i) (atIndex b i z) := by
  induction z using CompletedTensor.induct with
  | hc =>
    apply isClosed_eq continuous_id
    exact continuous_finsetSum _ (fun i _ ↦ continuous_pureTensor.comp
      (continuous_const.prodMk (atIndex b i (F := F)).continuous))
  | h x u =>
    simp only [index_pure]
    have e := congrArg (fun y ↦ pure (F := F) y u) (b.sum_repr x)
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply] at e
    change pure x u = ∑ i, pure (b i) (b.repr x i • u)
    simp only [map_smul]
    exact e.symm
  | ha x y hx hy =>
    simp only [map_add]
    change x + y = ∑ i, pure (b i) (atIndex b i x + atIndex b i y)
    simp only [map_add,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) hx hy

theorem expansion_injective {u v : CompletedTensor E F}
    (h : ∀ i, atIndex b i u = atIndex b i v) : u = v :=
  (expansion b u).trans ((Finset.sum_congr rfl (fun i _ ↦ congrArg _ (h i))).trans
    (expansion b v).symm)

theorem tensor_continuous {G : Type} [TopologicalSpace G]
    (π : G → E →L[ℂ] E) (ρ : G → F →L[ℂ] F)
    (a : ∀ x, Continuous fun g ↦ π g x) (h : ∀ u, Continuous fun g ↦ ρ g u)
    (z : CompletedTensor E F) : Continuous fun g ↦ CompletedTensor.map (π g) (ρ g) z := by
  rw [expansion (Module.finBasis ℂ E) z]
  simp only [map_sum,CompletedTensor.map_pure]
  exact continuous_finsetSum _ (fun _ _ ↦ continuous_pureTensor.comp ((a _).prodMk (h _)))

end BMSZ.Howe.CompactSource
