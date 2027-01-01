import CombUnipotent.KazhdanLusztig.CanonicalKL
import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneKFamilies

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance Polynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Identification of both R and Kazhdan–Lusztig polynomials in F3. -/
theorem transport_polynomials (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (x y : W) :
    rPolynomial cs' (e x) (e y) = rPolynomial cs x y ∧
    klPolynomial cs' (e x) (e y) = klPolynomial cs x y := by
  have h := transport_families cs cs' e f hs
  constructor
  · have h' := congrArg (fun F : PolynomialFamilies W => F.1 x y) h
    exact h'
  · have h' := congrArg (fun F : PolynomialFamilies W => F.2 x y) h
    exact h'

end BMSZ.Counting.Hecke
