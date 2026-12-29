import CombUnipotent.AC.LaurentSections

/-! # Reading the Laurent coefficients in a filtration with offset
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular
open Filtered

variable {V X T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup T] [Module ℂ T] (F : Layers V X) (he : ∀ x, ∃ n, x ∈ F.space n)
    (b : ℤ) (j : T →ₗ[ℂ] (ℤ → X))
    (hr : j.range = ((Natural.levels F he).delay b).rees)

def axisSequence : T →ₗ[ℂ] ((Natural.levels F he).delay b).rees :=
  j.codRestrict _ (fun x ↦ hr ▸ LinearMap.mem_range_self j x)

theorem axis_sequence_onto : Function.Surjective (axisSequence F he b j hr) := by
  intro z
  have hz : z.val ∈ j.range := by rw [hr]; exact z.prop
  obtain ⟨x,hx⟩ := hz
  exact ⟨x,Subtype.ext hx⟩

def readSection : T →ₗ[ℂ] F.sections :=
  (Natural.sections F he b).toLinearMap.comp (axisSequence F he b j hr)

theorem read_section_apply (x : T) (n : ℕ) :
    (readSection F he b j hr x).val n = j x (n+b) := rfl

def readSymbol : T →ₗ[ℂ] F.Gr := F.lower.mkQ.comp (readSection F he b j hr)

theorem read_symbol_onto : Function.Surjective (readSymbol F he b j hr) :=
  F.lower.mkQ_surjective.comp ((Natural.sections F he b).surjective.comp
    (axis_sequence_onto F he b j hr))

end BMSZ.AC.Rees
