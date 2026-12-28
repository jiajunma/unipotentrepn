import CombUnipotent.Theory.GoodOscillatorPair
import CombUnipotent.Theory.GoodDirectionsLift

/-! # An ordered product of one-parameter subgroups in the full real tangent space -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open NormedSpace ContinuousLinearMap

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G]
  [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M]
  (T : G →* M) (V : Submodule ℝ M)

def Exponentials : Prop :=
  ∀ X : V, ∃ d : ℝ → G, Direction d ∧ ∀ t, T (d t) = exp (t • (X : M))

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

private theorem axis_strict (X : M) (p : N →L[ℝ] ℝ) :
    HasStrictFDerivAt (fun z ↦ exp (p z • X)) ((toSpanSingleton ℝ X).comp p) 0 := by
  have := FiniteDimensional.completeSpace ℝ M
  have hd : HasStrictDerivAt (fun t : ℝ ↦ exp (t • X)) X (p 0) := by
    simpa only [map_zero,zero_smul,NormedSpace.exp_zero,one_mul] using!
      hasStrictDerivAt_exp_smul_const X (0:ℝ)
  exact hd.hasStrictFDerivAt.comp _ p.hasStrictFDerivAt

omit [IsTopologicalGroup G] [T1Space G] in
private theorem word_sum (h : Exponentials T V) {ι : Type*} (s : Finset ι)
    (v : ι → V) (L : ι → N →L[ℝ] ℝ) :
    ∃ u : N → G, Extension.Product {d | Direction d} u ∧
      HasStrictFDerivAt (T ∘ u) (∑ i ∈ s,(toSpanSingleton ℝ (v i).val).comp (L i)) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ 1,Extension.Product.unit,?_⟩
    rw [Finset.sum_empty]
    exact hasStrictFDerivAt_const _ _
  | insert i s hi ih =>
    obtain ⟨u,hu,hdu⟩ := ih
    obtain ⟨d,hd,he⟩ := h (v i)
    refine ⟨fun z ↦ u z*d (L i z),hu.step hd hd (L i),?_⟩
    rw [Finset.sum_insert hi,add_comm]
    have hm : T ∘ (fun z ↦ u z*d (L i z)) =
        (T ∘ u)*(fun z ↦ exp (L i z • (v i : M))) :=
      funext fun z ↦ (map_mul _ _ _).trans (congrArg (T (u z) * ·) (he _))
    rw [hm]
    apply (hdu.mul' (axis_strict (v i).val (L i))).congr_fderiv
    simp only [Function.comp_apply,hu.zero,map_one,map_zero,zero_smul,NormedSpace.exp_zero,
      one_smul,MulOpposite.op_one]
    rw [add_comm]

omit [IsTopologicalGroup G] [T1Space G] in
theorem word (h : Exponentials T V) :
    ∃ u : V → G, Extension.Product {d | Direction d} u ∧
      HasStrictFDerivAt (T ∘ u) V.subtypeL 0 := by
  let b := Module.finBasis ℝ V
  let L := fun i ↦ (b.coord i).toContinuousLinearMap
  let g := fun i ↦ (toSpanSingleton ℝ (b i).val).comp (L i)
  obtain ⟨u,hu,hd⟩ := word_sum T V h Finset.univ b L
  have hh : (∑ i, g i) = V.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    have hm (s : Finset (Fin (Module.finrank ℝ V))) :
        (∑ i ∈ s,g i) x = V.subtype (∑ i ∈ s,b.repr x i • b i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi,add_apply,map_add,ih]
        rfl
    rw [hm,b.sum_repr]
    rfl
  exact ⟨u,hu,hd.congr_fderiv hh⟩

end BMSZ.Theory.GoodOscillator
