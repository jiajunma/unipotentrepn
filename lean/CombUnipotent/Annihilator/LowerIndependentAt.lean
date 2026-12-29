import CombUnipotent.Annihilator.LeadingShort
import CombUnipotent.Annihilator.LeadingInjective
import CombUnipotent.Annihilator.LowerBracket
import CombUnipotent.Annihilator.VermaMonomials

/-! # Every nonzero Verma vector is free over the negative algebra
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)
    {M : Fibre D.U} {v : M.V} {ν : B.Weight}

theorem independent_at (hk : PBW.relations M v = R.relations ν)
    (hc : Function.Surjective (PBW.onVector M v)) (x : M.V) (hx : x ≠ 0) :
    LinearIndependent ℂ (R.lowerVector M x) := by
  let b := Basis.mk (R.lower_independent hk) (R.lower_span (M := M) (v := v) (ν := ν) ⟨hk.ge,hc⟩)
  have hb (t) : b t = R.lowerVector M v t := Basis.mk_apply _ _ _
  refine Word.leading_independent b (fun s ↦ M.d (word R.lower s.toList)) ?_ x hx
  intro r s t hd
  let f := (b.coord r).comp (PBW.onVector M v)
  have e (a : Multiset R.positive) : f (word R.lower a.toList) = if a = r then 1 else 0 := by
    change b.coord r (R.lowerVector M v a) = _
    rw [← hb, Basis.coord_apply, Basis.repr_self_apply]
  have hp := Word.leading_product R.lower R.lower_closed f r
    (fun a ↦ (e a).trans (by by_cases h : a = r <;> simp [h])) s t hd
  rw [hb]
  change b.coord r (M.d _ (M.d _ v)) = _
  change b.coord r (M.d (_ * _) v) = _ at hp
  rwa [map_mul, mul_apply_eq_comp] at hp

end BMSZ.Counting.Continuation.AV.Flag.Roots
