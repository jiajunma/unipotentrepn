import CombUnipotent.Annihilator.StringInImage
import CombUnipotent.Annihilator.OreConstruction
import CombUnipotent.Annihilator.AdNilpotent
import CombUnipotent.Annihilator.VermaPrimitive

/-! # An integral simple descendant contains every negative highest string
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

open StringOperator

theorem lower_ad_nil (a : R.positive) (t : D.U) :
    ∃ k : ℕ, (fun z : D.U ↦ R.lower a * z - z * R.lower a)^[k] t = 0 := by
  have h := (R.negative_root a).2 (R.coroot a.val)
  rw [LinearMap.neg_apply, R.pair _ a.prop] at h
  obtain ⟨n,_,hn⟩ := D.ad_nilpotent _ _ (by norm_num : (-2 : ℂ) ≠ 0) h
  obtain ⟨b,hb⟩ := D.ad_path (R.negative a) n hn t
  exact OrePowers.nil_of_path hb

theorem in_lower_image {N M : Fibre D.U}
    (f : N.V →ₗ[ℂ] M.V) (hf : ∀ u x, f (N.d u x) = M.d u (f x))
    (v : M.V) (hv : ∀ x, ∃ a, M.d a v = x)
    (a : R.simples) (n : ℕ) (hi : M.d (R.lower a.val ^ n) v ∈ LinearMap.range f)
    {μ : B.Weight} (hm : ∀ j : ℕ, (μ - R.rho) (R.coroot a.val.val) ≠ j)
    (x : M.V) (hr : R.relations μ ≤ PBW.relations M x) :
    x ∈ LinearMap.range f := by
  obtain ⟨e,he,t⟩ := R.fixed_triple a.val
  exact negative_entry N.d M.d f hf v hv (D.gen e) (R.lower a.val)
    (D.gen (R.coroot a.val.val).val) (R.lower_ad_nil a.val) n hi x _ hm
    (pair_action M t.lie_e_f) (coroot_steps M R a.val he (R.negative_root a.val)).2
    (R.kills_highest hr a.val he) (R.highest_weight hr _)

end BMSZ.Counting.Continuation.AV.Flag.Roots
