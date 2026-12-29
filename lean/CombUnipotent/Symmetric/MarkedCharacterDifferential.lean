import CombUnipotent.Symmetric.MarkedCharacterRates
import CombUnipotent.Symmetric.MarkedMotionDual

/-! # The character differential on the whole complex diagonal algebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {x : Marked n} {u : Bool} {V : Type*} [AddCommGroup V] [Module ℂ V]
  (B : Basis (Fin n) ℂ V) {G : Type*} [Monoid G] (e : x.motions u → G)

/-- Test on the real one-parameter subgroups at the identity.
The argument of the functional lies in the actual diagonal algebra. -/
def HasCartanDifferential (χ : G →* ℂ) (d : Dual ℂ (diagonalLie B)) : Prop :=
  ∀ v : x.motions u, HasDerivAt (fun t : ℝ ↦ χ (e (t • v)))
    (d ((diagonalEquiv B).symm v.val)) 0

theorem exists_cartan_differential [TopologicalSpace G] (h₀ : e 0 = 1)
    (hm : ∀ v w, e (v + w) = e v * e w)
    (he : ∀ v, Continuous fun t : ℝ ↦ e (t • v)) (χ : G →* ℂ) (hχ : Continuous χ) :
    ∃! d : Dual ℂ (diagonalLie B), HasCartanDifferential B e χ d := by
  obtain ⟨D, h⟩ := linear_rate e h₀ hm he χ hχ
  refine ⟨diagonalRate B D, fun v ↦ ?_, fun _ h' ↦ ?_⟩
  · rw [diagonalRate_apply]
    exact h v
  · exact diagonalRate_ext (x := x) (u := u) B fun v ↦
      ((h' v).unique (h v)).trans (diagonalRate_apply B D v).symm

variable {B e} {χ ψ : G →* ℂ} {d d' : Dual ℂ (diagonalLie B)}

theorem HasCartanDifferential.unique (h : HasCartanDifferential B e χ d)
    (h' : HasCartanDifferential B e χ d') : d = d' :=
  diagonalRate_ext (x := x) (u := u) B fun v ↦ (h v).unique (h' v)

theorem HasCartanDifferential.exp (h : HasCartanDifferential B e χ d)
    (h₀ : e 0 = 1) (hm : ∀ v w, e (v + w) = e v * e w) (v : x.motions u) :
    χ (e v) = Complex.exp (d ((diagonalEquiv B).symm v.val)) :=
  rayRate_exp (E := x.motions u) (fun z ↦ χ (e z))
    (fun z : x.motions u ↦ d ((diagonalEquiv B).symm z.val))
    (by simp only [h₀, map_one]) (fun z w ↦ by simp only [hm, map_mul]) (fun z ↦ h z) v

theorem HasCartanDifferential.mul (h : HasCartanDifferential B e χ d)
    (h' : HasCartanDifferential B e ψ d') (h₀ : e 0 = 1) :
    HasCartanDifferential B e (χ * ψ) (d + d') := by
  intro v
  exact rayRate_mul (E := x.motions u) (fun z ↦ χ (e z))
    (fun z : x.motions u ↦ d ((diagonalEquiv B).symm z.val))
    (fun z ↦ ψ (e z)) (fun z : x.motions u ↦ d' ((diagonalEquiv B).symm z.val))
    (by simp only [h₀, map_one]) (by simp only [h₀, map_one]) (fun z ↦ h z) (fun z ↦ h' z) v

end BMSZ.Counting.Symmetric.Marked.Cartan
