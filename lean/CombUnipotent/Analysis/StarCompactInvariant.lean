import CombUnipotent.Analysis.StarCompactSource
import CombUnipotent.Analysis.StarClosureAction

/-! # Coinvariance of the star map and its cokernel action -/

noncomputable section
namespace BMSZ.Analysis.StarExact
open MeasureTheory Topology QuotientDual

variable {U V W Z : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {B : Pairing U V} {C : Pairing W Z} {f : U →L[ℂ] W}
variable {G E F X Y : Type*}
  [MeasurableSpace G] {dg : Measure G}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {A : G → Pairing E F}
  {a : G → U →L[ℂ] U} {b : G → W →L[ℂ] W}
  {p : CompletedTensor E U →L[ℂ] X} {q : CompletedTensor E W →L[ℂ] Y}
variable {D : Type*}
  {s : D → U →L[ℂ] U} {s' : D → W →L[ℂ] W}
  {t : D → X →L[ℂ] X} {t' : D → Y →L[ℂ] Y}

open CompletedTensor

theorem IntegralTests.invariant [Group G] [MeasurableMul G] [dg.IsMulRightInvariant]
    (I : IntegralTests dg A B a p) (π : G → E →L[ℂ] E)
    (hπ : ∀ g h x y, A g (π h x) y = A (g*h) x y)
    (ha : ∀ g h u, a g (a h u) = a (g*h) u)
    (h : G) (z : CompletedTensor E U) : p (diagonal π a h z) = p z := by
  rw [← sub_eq_zero,← map_sub,I.zero]
  intro y v
  obtain ⟨L,hL⟩ := I.first y v
  have he : L.comp (diagonal π a h) = L := by
    apply CompletedTensor.ext
    intro x u
    rw [ContinuousLinearMap.comp_apply,diagonal,CompletedTensor.map_pure,← hL,← hL,I.pure,I.pure]
    simp only [hπ,ha]
    exact integral_mul_right_eq_self (μ := dg) (fun g ↦ A g x y * B (a g u) v) h
  rw [hL,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun he z

abbrev Cokernel (d : X →L[ℂ] Y) := Y ⧸ d.range

def cokAction [IsTopologicalAddGroup Y] {d : X →L[ℂ] Y}
    (hd : ∀ k x, d (t k x) = t' k (d x)) (k : D) : Cokernel d →L[ℂ] Cokernel d :=
  d.range.liftQL (d.range.mkQL.comp (t' k)) (by
    rintro _ ⟨x,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,hd k x⟩)

@[simp] theorem cokAction_mk [IsTopologicalAddGroup Y] {d : X →L[ℂ] Y}
    (hd : ∀ k x, d (t k x) = t' k (d x)) (k : D) (y : Y) :
    cokAction hd k (d.range.mkQ y) = d.range.mkQ (t' k y) := rfl

theorem cokAction_exact [IsTopologicalAddGroup Y] {d : X →L[ℂ] Y} :
    Function.Exact d d.range.mkQL ∧ Function.Surjective d.range.mkQL ∧ IsOpenMap d.range.mkQL :=
  ⟨fun _ ↦ Submodule.Quotient.mk_eq_zero _,d.range.mkQ_surjective,d.range.isOpenMap_mkQ⟩
end BMSZ.Analysis.StarExact
