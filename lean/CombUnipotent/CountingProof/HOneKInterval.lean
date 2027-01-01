import CombUnipotent.KazhdanLusztig.CanonicalKL
import CombUnipotent.CountingProof.HeckeAction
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

/-- The interval bijection with its prescribed underlying map. -/
theorem transport_interval (e : W ≃* W') (f : B ≃ B')
    (hs : ∀ i, e (cs.simple i) = cs'.simple (f i)) (x y : W) :
    ∃ E : Interval cs x y ≃ Interval cs' (e x) (e y), ∀ z, (E z).val = e z.val := by
  classical
  refine
    ⟨{
      toFun := fun z =>
        ⟨e z.val,
          (transport_bruhat_iff cs cs' e f hs x z.val).mpr z.property.1,
          (transport_bruhat_iff cs cs' e f hs z.val y).mpr z.property.2⟩
      invFun := fun t =>
        ⟨e.symm t.val,
          (transport_bruhat_iff cs cs' e f hs x (e.symm t.val)).mp
            (by simpa using t.property.1),
          (transport_bruhat_iff cs cs' e f hs (e.symm t.val) y).mp
            (by simpa using t.property.2)⟩
      left_inv := by
        intro z
        apply Subtype.ext
        simp
      right_inv := by
        intro t
        apply Subtype.ext
        simp
    }, fun z => rfl⟩

end BMSZ.Counting.Hecke
