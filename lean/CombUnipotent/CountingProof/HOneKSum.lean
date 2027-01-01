import CombUnipotent.KazhdanLusztig.CanonicalKL
import CombUnipotent.CountingProof.HeckeAction
import CombUnipotent.CountingProof.HOneKInterval
import CombUnipotent.CountingProof.HOneKRank
import CombUnipotent.CountingProof.HOneFIff

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance Polynomial
open scoped Classical

universe u v u' v'
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)
variable {B' : Type u'} {W' : Type v'} [Group W'] {M' : CoxeterMatrix B'}
variable (cs' : CoxeterSystem M' W')

/-- Reindex the full reciprocity sum on the interval. -/
theorem pull_reciprocity (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (F : PolynomialFamilies W')
    (hF : NormalizedKL cs' F) (x y : W) (h : BruhatLE cs x y) :
    reflect (rankDifference cs x y) ((pullFamilies e F).2 x y) =
      ∑ᶠ z : Interval cs x y, (pullFamilies e F).1 x z.val * (pullFamilies e F).2 z.val y := by
  have horder : BruhatLE cs' (e x) (e y) :=
    (transport_bruhat_iff cs cs' e f hs x y).2 h
  obtain ⟨E, hE⟩ := transport_interval cs cs' e f hs x y
  calc
    reflect (rankDifference cs x y) ((pullFamilies e F).2 x y) =
        reflect (rankDifference cs' (e x) (e y)) (F.2 (e x) (e y)) := by
      simp only [pullFamilies, transport_rank cs cs' e f hs x y]
    _ = ∑ᶠ z : Interval cs' (e x) (e y),
        F.1 (e x) z.val * F.2 z.val (e y) :=
      hF.reciprocity (e x) (e y) horder
    _ = ∑ᶠ z : Interval cs x y,
        F.1 (e x) (e z.val) * F.2 (e z.val) (e y) := by
      simpa only [hE] using
        (finsum_comp_equiv
          (f := fun w : Interval cs' (e x) (e y) =>
            F.1 (e x) w.val * F.2 w.val (e y)) E).symm
    _ = ∑ᶠ z : Interval cs x y,
        (pullFamilies e F).1 x z.val * (pullFamilies e F).2 z.val y := rfl

end BMSZ.Counting.Hecke
