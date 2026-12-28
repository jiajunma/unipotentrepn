import CombUnipotent.Theory.GoodIntegralOscillatorTubeValue

/-! # Pointwise first derivatives in each of the real directions -/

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

variable {b : Bool} {i : Fin n} {c : ℂ} (g : D.Arc i (star b c))
  (a : ℤ) (p : Polynomials n)

theorem point (x : R.native.K) :
    HasDerivAt (fun t ↦ B.compact (L.τ (g.path t) (D.embed b a p)) x)
      (star b (Quat.det R x) ^ (-a - (n:ℤ)) *
        velocity a i (reflected b (D.Z x)) (negative i) c p) 0 := by
  obtain ⟨d,y,h₀,hd,hx,hv,hk,hp⟩ := g.moves x
  have hd₀ : star b (d 0) = 1 := by cases b <;> simp [star,h₀]
  have ht (j) : HasDerivAt (fun t ↦ reflected b (D.Z (y t)) j)
      (graph i (reflected b (D.Z x)) c j) 0 := by
    rw [← graph_orientation]
    exact star_derivative b (hv j)
  have hf := Variation.derivative a i p (c := c) (Z := reflected b (D.Z x))
    (Y := negative i) (d := fun t ↦ star b (d t)) (W := fun t ↦ reflected b (D.Z (y t)))
    hd₀ (scalar_tangent b hd) (congrArg (reflected b) hx) ht
  have he (t) := (hp t (D.embed b a p)).trans (D.weight b (hk t) a p)
  simp_rw [he]
  exact hf.const_mul _

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
