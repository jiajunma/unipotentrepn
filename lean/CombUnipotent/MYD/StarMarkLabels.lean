import CombUnipotent.MYD.StarMarkProgram
import CombUnipotent.MYD.StarMarkNormalize
import CombUnipotent.MYD.StarMarkErratum
import CombUnipotent.MYD.ACUniform
import CombUnipotent.MYD.DoubleMap

/-! # All six label maps in the marked group of (9.30) -/

noncomputable section
namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Counting Orbit Orbit.MYD Quaternionic
open _root_.ILS (MarkedCycle)
variable {xs : DualPart} {s : Kind} {z w : Signs}

/-- At a fixed real form the star labels are precisely the marked diagrams. -/
def starMarkedEquiv (h : OrbitInput xs (root s)) (hq : quaternionic s) (z : Signs) :
    Labels xs s z ≃ ↥(markedFibre s (bvCols xs (root s)) z) :=
  (starEquiv h hq z).trans (starFibre hq _ z).symm

theorem starMarkedEquiv_forget (h : OrbitInput xs (root s)) (hq : quaternionic s)
    (z : Signs) (t : Labels xs s z) :
    forget (starMarkedEquiv h hq z t).val = (starEquiv h hq z t).val :=
  forget_putMarks _

/-- Use one common codomain for all six groups, with the canonical
nonnegative markings in the quaternionic types. -/
def markedLabelCycle (h : OrbitInput xs (root s)) (z : Signs) (t : Labels xs s z) :
    MarkedCycle :=
  Sum.elim id putMarks (labelCycle h z t)

theorem markedLabelCycle_ordinary (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (t : Labels xs s z) :
    markedLabelCycle h z t = ordinaryCycle h hr z t := by
  rw [markedLabelCycle,labelCycle_ordinary h hr]
  rfl

theorem markedLabelCycle_star (h : OrbitInput xs (root s)) (hq : quaternionic s)
    (z : Signs) (t : Labels xs s z) :
    markedLabelCycle h z t = (starMarkedEquiv h hq z t).val := by
  rw [markedLabelCycle,labelCycle_star h hq]
  rfl

/-- Evaluation on the original C* label uses the operator recursion. -/
theorem markedLabelCycle_C (h : OrbitInput xs .C) (z : Signs) (t : Labels xs .Cstar z) :
    markedLabelCycle (s := .Cstar) h z t =
      markedC h (((extendedEquiv (s := .Cstar) h z).symm t.1 :
        {u : ExtC xs // u.2.sign = z}).val) := by
  rw [markedLabelCycle_star (s := .Cstar) h rfl,markedC_eq]
  rfl

theorem markedLabelCycle_D (h : OrbitInput xs .D) (z : Signs) (t : Labels xs .Dstar z) :
    markedLabelCycle (s := .Dstar) h z t =
      markedD h (((extendedEquiv (s := .Dstar) h z).symm t.1 :
        {u : ExtD xs // u.2.signature = z}).val) := by
  rw [markedLabelCycle_star (s := .Dstar) h rfl,markedD_eq]
  rfl

theorem markedLabelCycle_mem (h : OrbitInput xs (root s)) (z : Signs) (t : Labels xs s z) :
    markedLabelCycle h z t ∈ Submodule.span ℤ (markedFibre s (bvCols xs (root s)) z) := by
  cases hq : quaternionic s
  · rw [markedLabelCycle_ordinary h hq]
    have hs := simple h hq t
    rw [← expansion (ordinaryCycle h hq z t)]
    apply Submodule.sum_mem
    intro x hx
    apply Submodule.smul_mem
    apply Submodule.subset_span
    obtain ⟨E,he,hz,rfl⟩ := (hs.2.2 x hx).2
    exact ⟨E,by rw [← root_ordinary hq,typed_iff_validFor]; exact he.valid,
      he.shape,by simpa [SYD.unmark_sig,SYD.intPair,Prod.ext_iff] using hz,rfl⟩
  · rw [markedLabelCycle_star h hq]
    exact Submodule.subset_span (starMarkedEquiv h hq z t).prop

theorem markedLabelCycle_eq_iff (h : OrbitInput xs (root s))
    (t : Labels xs s z) (u : Labels xs s w) :
    markedLabelCycle h z t = markedLabelCycle h w u ↔ labelCycle h z t = labelCycle h w u := by
  refine ⟨fun he ↦ ?_,congrArg (Sum.elim id putMarks)⟩
  cases hq : quaternionic s
  · rw [labelCycle_ordinary h hq,labelCycle_ordinary h hq,Sum.inl.injEq]
    rwa [markedLabelCycle_ordinary h hq,markedLabelCycle_ordinary h hq] at he
  · rw [labelCycle_star h hq,labelCycle_star h hq,Sum.inr.injEq]
    rw [markedLabelCycle_star h hq,markedLabelCycle_star h hq] at he
    rw [← starMarkedEquiv_forget,he,starMarkedEquiv_forget]

theorem allMarkedLabelCycles_injective_iff (h : OrbitInput xs (root s)) :
    Function.Injective (fun t : Σ z, Labels xs s z ↦ markedLabelCycle h t.1 t.2) ↔
      CycleCriterion xs s := by
  rw [← allLabelCycles_injective_iff h]
  simp only [Function.Injective,allLabelCycles,markedLabelCycle_eq_iff h]

theorem markedLabelCycle_range_star (h : OrbitInput xs (root s)) (hq : quaternionic s)
    (z : Signs) :
    Set.range (markedLabelCycle h z) = markedFibre s (bvCols xs (root s)) z := by
  ext c
  constructor
  · rintro ⟨t,rfl⟩
    rw [markedLabelCycle_star h hq]
    exact (starMarkedEquiv h hq z t).prop
  · intro hc
    obtain ⟨t,ht⟩ := (starMarkedEquiv h hq z).surjective ⟨c,hc⟩
    exact ⟨t,by rw [markedLabelCycle_star h hq,ht]⟩

/-- The single-diagram image condition in the common codomain. -/
theorem markedLabelCycle_range_iff (h : OrbitInput xs (root s)) :
    (∀ z : FormIndex xs s, Set.range (markedLabelCycle h z.val) =
      markedFibre s (bvCols xs (root s)) z.val) ↔ quaternionic s = true ∨ Quasi xs (root s) := by
  cases hq : quaternionic s
  · rw [← hq,← labelCycle_range_iff h]
    apply forall_congr'
    intro z
    have he : labelCycle h z.val = Sum.inl ∘ ordinaryCycle h hq z.val :=
      funext (labelCycle_ordinary h hq z.val)
    have he' : markedFibre s (bvCols xs (root s)) z.val = DiagramFibre xs (root s) z.val := by
      rw [← markedFibre_bv,root_ordinary hq]
    rw [funext (markedLabelCycle_ordinary h hq z.val),he',he,Set.range_comp,
      singleCycleFibre,ite_eq_right (by simp [hq])]
    exact (Set.image_injective.mpr Sum.inl_injective).eq_iff.symm
  · exact ⟨fun _ ↦ Or.inl rfl,fun _ z ↦ markedLabelCycle_range_star h hq z.val⟩

end BMSZ.Construction
