import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedDomination

/-! # Extending a finite trace on tests of fixed support -/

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

def finitePatch (R : ClassicalGroup) (S : Set R.G) : Submodule ℂ (testFunctions R.G) where
  carrier := {f | f.val ∈ tests R ∧ ∀ x ∉ S, f.val x = 0}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ ↦ rfl⟩
  add_mem' := fun hf hg ↦ ⟨Submodule.add_mem _ hf.1 hg.1,
    fun x hx ↦ by simp [hf.2 x hx,hg.2 x hx]⟩
  smul_mem' := fun c _ hf ↦ ⟨Submodule.smul_mem _ c hf.1,fun x hx ↦ by simp [hf.2 x hx]⟩

def underlying (R : ClassicalGroup) (S : Set R.G) :
    finitePatch R S →ₗ[ℂ] tests R where
  toFun f := ⟨f.val.val,f.prop.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Patch (t : tests R →ₗ[ℂ] ℂ) (S : Set R.G)
    (T : testFunctions R.G →ₗ[ℂ] ℂ) : Prop where
  bounded : FiniteOrder T
  value : ∀ g : tests R, (∀ x ∉ S, g.val x = 0) → T (restrict R g) = t g

variable {t : tests R →ₗ[ℂ] ℂ}

theorem FiniteBound.patch (h : FiniteBound t) (S : Set R.G) (hS : IsCompact S) :
    ∃ T, Patch t S T := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨I,M,hM,h⟩ := h S hS
  let p := (normSeminorm ℂ _).comp ((M : ℂ) • sampleJets I S)
  have pe (f : testFunctions R.G) : p f = M * ‖sampleJets I S f‖ := by
    change ‖(M : ℂ) • sampleJets I S f‖ = _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM]
  let u := t.comp (underlying R S)
  have hu (f : finitePatch R S) : ‖u f‖ ≤ p f.val := by
    rw [pe,mul_comm M]
    apply h (underlying R S f) _ (norm_nonneg _)
    · exact fun x hx ↦ by by_contra hn; exact hx (f.prop.2 x hn)
    intro w hw x hx
    exact ((sampleJets I S f.val ⟨w,hw⟩).norm_coe_le_norm ⟨x,hx⟩).trans
      (norm_le_pi_norm (sampleJets I S f.val) ⟨w,hw⟩)
  obtain ⟨T,hT,hp⟩ := Module.Dual.exists_extension_of_le_seminorm _ u hu
  exact ⟨T,finiteOrder_of_domination (S := S) I hM (fun f ↦ (hp f).trans (pe f).le),fun g hg ↦
    hT ⟨restrict R g,g.prop,hg⟩⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
