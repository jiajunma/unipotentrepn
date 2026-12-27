import CombUnipotent.Analysis.IntegralFockRealBasis

/-! # Palindromic products of the real coordinate directions -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Polar.Lie RootDensity SectionTen.Moment SectionTen.Moment.Fock
  SectionTen.Moment.Fock.Schrodinger NormedSpace
open scoped Matrix.Norms.Operator

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel H} {a : Signature}
  (D : Extension G M a) [IsTopologicalGroup G] [T2Space G]
  (hf : (D.cover.proj.ker : Set G).Finite)

def letters (C : ClassicalSpace V) : List (Schrodinger.Index C) :=
  let l := (Finset.univ : Finset (Schrodinger.Index C)).toList
  l ++ l.reverse

omit [FiniteDimensional ℂ V] in
theorem letters_reverse (C : ClassicalSpace V) : (letters C).reverse = letters C := by
  simp [letters]

omit [FiniteDimensional ℂ V] in
theorem letters_sum {B : Type*} [AddCommMonoid B] (f : Schrodinger.Index C → B) :
    ((letters C).map f).sum = (∑ i, f i) + ∑ i, f i := by
  simp only [letters,List.map_append,List.sum_append,List.map_reverse,List.sum_reverse,
    ← List.sum_toFinset f (Finset.nodup_toList _),Finset.toList_toFinset]

def pathWord (l : List (Schrodinger.Index C)) (u : Room C) :=
  (l.map fun i ↦ (D.paths hf).line i (u i)).prod

theorem pathWord_zero (l) : D.pathWord hf l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (D.paths hf).line i 0 * D.pathWord hf l 0 = 1
    rw [((D.axes hf).axis i).zero,ih,one_mul]

theorem pathWord_cont (l) : Continuous (D.pathWord hf l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact ((((D.axes hf).axis i).cont).comp (continuous_apply i)).mul ih

theorem pathWord_inv (l) (u : Room C) :
    (D.pathWord hf l u)⁻¹ = D.pathWord hf l.reverse (-u) := by
  induction l with
  | nil => exact inv_one
  | cons i l ih =>
    change ((D.paths hf).line i (u i) * D.pathWord hf l u)⁻¹ = _
    rw [mul_inv_rev,ih,← ((D.axes hf).axis i).inverse]
    simp only [pathWord,List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,
      List.prod_singleton,Pi.neg_apply]

def letterMap (i : Schrodinger.Index C) : Room C →L[ℝ] Mat V :=
  (ContinuousLinearMap.proj i).smulRight (directions i)

private theorem mul_unit {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing B] [NormedAlgebra ℝ B]
    {f g : E → B} {u v : E →L[ℝ] B}
    (hf : HasStrictFDerivAt f u 0) (hg : HasStrictFDerivAt g v 0)
    (h : f 0 = 1) (k : g 0 = 1) : HasStrictFDerivAt (fun x ↦ f x * g x) (u + v) 0 := by
  have e := hf.mul' hg
  rw [h,k,one_smul,MulOpposite.op_one,one_smul,add_comm] at e
  exact e

theorem pathWord_strict (l) :
    HasStrictFDerivAt (fun u ↦ D.represent (D.pathWord hf l u))
      (l.map letterMap).sum 0 := by
  induction l with
  | nil => exact hasStrictFDerivAt_const (𝕜 := ℝ) (D.represent 1) (0 : Room C)
  | cons i l ih =>
    have h : HasStrictFDerivAt (fun u : Room C ↦ D.represent ((D.paths hf).line i (u i)))
        (letterMap i) 0 := by
      have h := (D.paths_strict hf i).hasStrictFDerivAt.comp (0 : Room C)
        (ContinuousLinearMap.proj i).hasStrictFDerivAt
      exact h
    have hh := mul_unit h ih (by rw [Pi.zero_apply,((D.axes hf).axis i).zero,map_one])
      (by rw [D.pathWord_zero,map_one])
    simp only [List.map_cons,List.sum_cons]
    simp only [pathWord,List.map_cons,List.prod_cons,map_mul]
    exact hh

def pal := D.pathWord hf (letters C)

theorem pal_inv (u) : (D.pal hf u)⁻¹ = D.pal hf (-u) := by
  rw [pal,D.pathWord_inv,letters_reverse]

def tangentMap (C : ClassicalSpace V) := ∑ i : Schrodinger.Index C, letterMap i

theorem pal_strict : HasStrictFDerivAt (fun u ↦ D.represent (D.pal hf u))
    (tangentMap C + tangentMap C) 0 := by
  have h := D.pathWord_strict hf (letters C)
  rw [letters_sum] at h
  exact h

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
