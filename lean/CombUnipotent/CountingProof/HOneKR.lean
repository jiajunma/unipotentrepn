import CombUnipotent.KazhdanLusztig.CanonicalKL
import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneKDescent

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance Polynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- The pulled back R family satisfies the left descent recursion. -/
theorem pull_R_recursion (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (F : PolynomialFamilies W')
    (hF : NormalizedKL cs' F) (x y : W) (i : B) (hy : cs.length (cs.simple i * y) < cs.length y) :
    (pullFamilies e F).1 x y =
      if cs.length (cs.simple i * x) < cs.length x then
        (pullFamilies e F).1 (cs.simple i * x) (cs.simple i * y)
      else
        (X - 1) * (pullFamilies e F).1 x (cs.simple i * y) +
          X * (pullFamilies e F).1 (cs.simple i * x) (cs.simple i * y) := by
  have h := hF.R_recursion (e x) (e y) (f i)
    ((transport_descent cs cs' e f hs i y).2 hy)
  simpa only [pullFamilies, map_mul, hs,
    transport_descent cs cs' e f hs] using h

end BMSZ.Counting.Hecke
