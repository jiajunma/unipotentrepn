import CombUnipotent.AC.ReesReadSection
import CombUnipotent.AC.Quotient

/-! # The compact action on the Laurent image induces the graded action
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

theorem read_compact {G : Type} (k : G → End ℂ X) (hF : Good F k)
    (g : G) (x y : T) (h : ∀ i, j y i = k g (j x i)) :
    readSymbol F he b j hr y = hF.graded g (readSymbol F he b j hr x) := by
  let z := readSection F he b j hr x
  let w : F.sections := ⟨fun n ↦ k g (z.val n), by
    obtain ⟨N,hN⟩ := z.prop.2
    exact ⟨fun n ↦ hF.stable g n _ (z.prop.1 n),N,fun n hn ↦ by simp [hN n hn]⟩⟩
  have e : readSection F he b j hr y = w := Subtype.ext (funext fun n ↦ h (n+b))
  exact congrArg F.lower.mkQ e

end BMSZ.AC.Rees
