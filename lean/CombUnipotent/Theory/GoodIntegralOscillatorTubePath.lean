import CombUnipotent.Theory.GoodIntegralOscillatorTubeBlocks

/-! # The normalized graph path from the defining representation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open Fischer.Motion
namespace Picture
variable (D : Picture B n)
open Fischer.Variation
open Analysis.OpenCell.Compact
open Complex (I)
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open scoped Matrix
open SiegelLength (plane)
open SiegelGraph (Tangent)

namespace Adapted
variable {D : Picture B n} (E : D.Adapted)

variable {i : Fin n} {c : ℂ} (g : E.Blocks i c) (x : R.native.K)

theorem denominator : HasDerivAt (fun t ↦ (E.move E.bottom x (g.path t)).det)
    (-2 * (c * D.Z x (Skew.diagonal i))) 0 := by
  have h₀ : E.move E.bottom x (g.path 0) = 1 := by rw [g.direction.zero,E.lower]
  rw [← D.trace]
  exact Fock.jacobi_one h₀ (E.below g x)

theorem quotient_velocity : Tangent
    (fun t ↦ E.move E.top x (g.path t) * (E.move E.bottom x (g.path t))⁻¹)
    (-root i (conj c) + D.coords x * (-(root i c * D.coords x))) := by
  have h₀ : E.move E.bottom x (g.path 0) = 1 := by rw [g.direction.zero,E.lower]
  have hd := (E.above g x).mul ((E.below g x).inverse h₀)
  rwa [h₀,inv_one,mul_one,g.direction.zero,E.upper] at hd

def arc (hc : s = .Cstar) (hn : SiegelGraph.Model.Normalized B n) : D.Arc i c where
  path := g.path
  direction := g.direction
  moves x := by
    choose y hy hk hv using fun t ↦ E.evaluate hc hn x (g.path t)
    refine ⟨_,y,?_,E.denominator g x,?_,?_,hk,hv⟩
    · rw [g.direction.zero,E.lower,Matrix.det_one]
    · have he := hy 0
      rw [g.direction.zero,E.upper,E.lower,inv_one,mul_one] at he
      exact funext fun ⟨i,j⟩ ↦ congrArg (fun M ↦ M i j) he.symm
    rintro ⟨r,t⟩
    have h := E.quotient_velocity g x r t
    simp_rw [hy,D.shift] at h
    exact h

end Adapted
end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
