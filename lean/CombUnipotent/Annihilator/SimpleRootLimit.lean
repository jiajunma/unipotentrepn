import CombUnipotent.Annihilator.SimpleSingular
import CombUnipotent.Annihilator.SingularRelations
import CombUnipotent.Annihilator.NaturalHighest
import CombUnipotent.Annihilator.StringDescent
import CombUnipotent.Annihilator.SimpleCyclic
import CombUnipotent.Annihilator.WeylWeightBound
import CombUnipotent.Annihilator.ChamberDirection
import CombUnipotent.Annihilator.NilpotentVector

/-! # Termination of the simple strings in the dominant simple quotient
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

open StringOperator

variable {D : LieData} {B : Flag D} (R : B.Roots)
variable {M : Fibre D.U} {δ : B.Weight} {v : M.V}

theorem simple_limit (s : M.Simple)
    (hr : R.relations (δ + R.rho) ≤ PBW.relations M v) (hv : v ≠ 0)
    (a : R.simples) {e f : D.L} (he : B.HasRoot a.val.val e)
    (hf : B.HasRoot (-a.val.val) f) (hef : ⁅e,f⁆ = (R.coroot a.val.val).val)
    (m : ℕ) (hm : δ (R.coroot a.val.val) = (m : ℂ)) :
    (M.d (D.gen f) ^ (m+1)) v = 0 := by
  let w := (M.d (D.gen f) ^ (m+1)) v
  let μ := δ - ((m : ℂ) + 1) • a.val.val
  have hw : v ∈ B.spaceAt M δ := by
    simpa only [add_sub_cancel_right] using R.highest_weight hr
  by_contra h
  have hq : R.IsSimpleQuotient (μ + R.rho) M :=
    ⟨s, w, h, R.singular_relations (R.lower_power_weight a.val hf hw m)
      (R.lower_power_singular a he hf hef hr hv m hm), simple_cyclic M.d s.2 w h⟩
  obtain ⟨H, hH⟩ := R.positive_cartan
  have le := R.weight_ceiling R.lowered hq hH hw hv
  exact (not_lt_of_ge le) (descending_weight_lt (δ H) (a.val.val H) (hH a.val) m)

/-- Local nilpotence of both simple root actions on every vector. -/
theorem integrable_pair (hq : R.IsSimpleQuotient (δ + R.rho) M)
    (hi : δ ∈ R.weightGroup) (hd : R.DominantWeight δ)
    (a : R.simples) {e f : D.L} (he : B.HasRoot a.val.val e)
    (hf : B.HasRoot (-a.val.val) f) (hef : ⁅e,f⁆ = (R.coroot a.val.val).val) (x : M.V) :
    x ∈ (M.d (D.gen e)).maxGenEigenspace 0 ∧
      x ∈ (M.d (D.gen f)).maxGenEigenspace 0 := by
  obtain ⟨s, v, hv, hr, -⟩ := hq
  obtain ⟨m, hm⟩ := nonnegative_integral _ (hi _ a.val.prop) (hd _ a.val.prop)
  have h₁ := he.2 (R.coroot a.val.val)
  have h₂ := hf.2 (R.coroot a.val.val)
  rw [R.pair _ a.val.prop] at h₁
  rw [LinearMap.neg_apply, R.pair _ a.val.prop] at h₂
  exact ⟨root_nilpotent M s _ e (by norm_num : (2 : ℂ) ≠ 0) h₁ hv
      (zero_power_mem _ v 1 (by rw [pow_one]; exact R.kills_highest hr a.val he)) x,
    root_nilpotent M s _ f (by norm_num : (-2 : ℂ) ≠ 0) h₂ hv
      (zero_power_mem _ v (m+1) (R.simple_limit s hr hv a he hf hef m hm)) x⟩

end BMSZ.Counting.Continuation.AV.Flag.Roots
