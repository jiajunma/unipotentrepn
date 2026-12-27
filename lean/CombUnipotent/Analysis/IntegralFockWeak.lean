import CombUnipotent.Analysis.IntegralFockPal
import CombUnipotent.Analysis.OpenCellCompactExtensionLine

/-! # Weak differentiation of words without smooth-vector assumptions -/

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

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {r : G →* (X →L[ℂ] X)} (F : Differential (D.paths hf) r)
  (hc : ∀ x, Continuous fun g ↦ r g x)

private theorem weak_line (x : X) (L : X →L[ℂ] ℂ) (g : G) (i) (t : ℝ) :
    HasDerivAt (fun s ↦ L (r (g * (D.paths hf).line i s) x))
      (L (r (g * (D.paths hf).line i t) (F.atLine i x))) t := by
  let k := g * (D.paths hf).line i t
  let f (s : ℝ) := L (r (g * (D.paths hf).line i s) x)
  have h : HasDerivAt (fun u ↦ f (t+u)) (L (r k (F.atLine i x))) (t-t) := by
    rw [sub_self]
    have he (u) : f (t+u) = L (r k (r ((D.paths hf).line i u) x)) := by
      unfold f
      rw [((D.axes hf).axis i).add,← mul_assoc,map_mul r]
      rfl
    simp only [he]
    exact F.deriv i x (L.comp (r k))
  simpa only [add_sub_cancel] using h.comp_sub_const t t

include hc in
theorem weak_word {u : ℝ → Room C} {v : Room C} (hu : u 0 = 0) (hv : HasDerivAt u v 0)
    (x : X) (L : X →L[ℂ] ℂ) (l : List (Schrodinger.Index C)) :
    HasDerivAt (fun t ↦ L (r (D.pathWord hf l (u t)) x))
      (l.map fun i ↦ v i • L (F.atLine i x)).sum 0 := by
  induction l using List.reverseRecOn with
  | nil => exact hasDerivAt_const (0 : ℝ) (L (r 1 x))
  | append_singleton l i ih =>
    let b (t : ℝ) := D.pathWord hf l (u t)
    have h : ContinuousAt b 0 := (D.pathWord_cont hf l).continuousAt.comp hv.continuousAt
    let A := (D.axes hf).axis i
    have hd : OpenCell.Compact.Direction ((D.paths hf).line i) := ⟨A.cont,A.zero,A.add⟩
    have he := OpenCell.Compact.Extension.line_step (f := fun g ↦ L (r g x))
      (g := fun g ↦ L (r g (F.atLine i x))) hd (L.continuous.comp (hc _))
      (fun g t ↦ D.weak_line hf F x L g i t) h ih
      (show u 0 i = 0 by rw [hu]; rfl) ((ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivAt
        (0:ℝ) hv)
    have hz : b 0 = 1 := by unfold b; rw [hu,D.pathWord_zero]
    rw [hz,map_one] at he
    simp only [pathWord,List.map_append,List.map_singleton,List.prod_append,List.prod_singleton,
      List.sum_append,List.sum_singleton]
    exact he

include hc in
theorem weak_pal {u : ℝ → Room C} {v : Room C} (hu : u 0 = 0) (hv : HasDerivAt u v 0)
    (x : X) (L : X →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L (r (D.pal hf (u t)) x))
      (L (∑ i, ((v i : ℂ) + v i) • F.atLine i x)) 0 := by
  have he := D.weak_word hf F hc hu hv x L (letters C)
  rw [letters_sum] at he
  rw [map_sum]
  simp only [map_add,map_smul,add_smul,Finset.sum_add_distrib]
  simp only [Complex.real_smul] at he
  exact he

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
