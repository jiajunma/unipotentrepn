import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedOrder

/-! # Closure of the kernel in finitely many uniform jet seminorms -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

variable {T : testFunctions R.G →ₗ[ℂ] ℂ}
  {S : Set R.G} {I : Finset (Word R)}

abbrev Samples (I : Finset (Word R)) (S : Set R.G) := ↥I → C(S,ℂ)

def sampleJets (I : Finset (Word R)) (S : Set R.G) :
    testFunctions R.G →ₗ[ℂ] Samples I S where
  toFun f w := ⟨fun x ↦ readJet w.val f x.val,
    (readJet_continuous _ _).comp continuous_subtypeVal⟩
  map_add' f g := by
    ext w x
    exact congrFun (map_add (readJet w.val) f g) x.val
  map_smul' c f := by
    ext w x
    exact congrFun (map_smul (readJet w.val) c f) x.val

def jetKernel (T : testFunctions R.G →ₗ[ℂ] ℂ) (I : Finset (Word R)) (S : Set R.G) :
    Submodule ℂ (Samples I S) where
  carrier := {x | ∃ f : testFunctions R.G, (∀ t ∉ S, f.val t = 0) ∧
    sampleJets I S f = x ∧ T f = 0}
  zero_mem' := ⟨0,fun _ _ ↦ rfl,map_zero _,map_zero _⟩
  add_mem' := by
    rintro x y ⟨f,hf,rfl,ht⟩ ⟨g,hg,rfl,hu⟩
    exact ⟨f+g,fun t h ↦ by simp [hf t h,hg t h],map_add _ _ _,by rw [map_add,ht,hu,add_zero]⟩
  smul_mem' := by
    rintro c x ⟨f,hf,rfl,ht⟩
    exact ⟨c • f,fun t h ↦ by simp [hf t h],map_smul _ _ _,by rw [map_smul,ht,smul_zero]⟩

theorem jetKernel_closure (hS : IsCompact S) {M : ℝ}
    (hb : ∀ (f : testFunctions R.G) (B : ℝ), 0 ≤ B → Function.support f.val ⊆ S →
      (∀ w ∈ I, ∀ x ∈ S, ‖readJet w f x‖ ≤ B) → ‖T f‖ ≤ B * M)
    (f : testFunctions R.G) (hs : ∀ t ∉ S, f.val t = 0)
    (h : sampleJets I S f ∈ (jetKernel T I S).topologicalClosure) :
    T f = 0 := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let x := sampleJets I S f
  have hc : IsClosed {z : Samples I S | ‖T f‖ ≤ ‖x-z‖ * M} :=
    isClosed_le continuous_const ((continuous_const.sub continuous_id).norm.mul continuous_const)
  have hz : (jetKernel T I S : Set (Samples I S)) ⊆ {z | ‖T f‖ ≤ ‖x-z‖ * M} := by
    rintro z ⟨g,hg,rfl,ht⟩
    have hm : Function.support (f-g).val ⊆ S := by
      intro t hn
      by_contra he
      exact hn (by simp [hs t he,hg t he])
    have hd (w) (hw : w ∈ I) (y) (hy : y ∈ S) :
        ‖readJet w (f-g) y‖ ≤ ‖sampleJets I S (f-g)‖ :=
      ((sampleJets I S (f-g) ⟨w,hw⟩).norm_coe_le_norm ⟨y,hy⟩).trans
        (norm_le_pi_norm (sampleJets I S (f-g)) ⟨w,hw⟩)
    have H := hb (f-g) _ (norm_nonneg _) hm hd
    rw [map_sub,map_sub,ht,sub_zero] at H
    exact H
  have h₀ : ‖T f‖ ≤ ‖x-x‖ * M := closure_minimal hz hc h
  simpa using h₀

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
