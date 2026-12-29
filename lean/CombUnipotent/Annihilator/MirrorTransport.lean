import CombUnipotent.Annihilator.SignedReflection
import CombUnipotent.Annihilator.AffineMirror

/-! # Permutation of integral affine root hyperplanes
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- The same transported index controls the affine form and the conjugated
reflection. Cartan integrality keeps its level integral. -/
theorem mirror_transport (a b : R.positive × ℤ) :
    ∃ (c : R.positive × ℤ) (d : ℤ), d * d = 1 ∧
      (∀ x, R.wallForm b (R.mirror a x) = (d : ℂ) * R.wallForm c x) ∧
      R.mirror b * R.mirror a = R.mirror a * R.mirror c := by
  obtain ⟨u, d, hd, hu, ht⟩ := R.signed_reflection a.1 b.1
  obtain ⟨m, hm⟩ := R.root_integer a.1 b.1
  let c : R.positive × ℤ := (u, d * (b.2 - a.2 * m))
  have he : (d : ℂ) * d = 1 := by exact_mod_cast hd
  have hc (x : B.Weight) :
      R.wallForm b (R.mirror a x) = (d : ℂ) * R.wallForm c x := by
    rw [R.mirror_eq, wallForm, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      ht, hm]
    simp only [wallForm, c, Int.cast_mul, Int.cast_sub]
    rw [mul_sub, ← mul_assoc, he]
    ring
  have hi : R.reflect a.1 c.1.val = (d : ℂ) • b.1.val := by
    have hh : c.1.val = (d : ℂ) • R.reflect a.1 b.1.val := by
      rw [hu, smul_smul, he, one_smul]
    rw [hh, map_smul]
    exact congrArg ((d : ℂ) • ·) ((R.reflect a.1).symm_apply_apply b.1.val)
  refine ⟨c, d, hd, hc, ?_⟩
  ext x : 1
  change R.mirror b (R.mirror a x) = R.mirror a (R.mirror c x)
  rw [R.mirror_apply b, hc, R.mirror_eq a, R.mirror_eq a, R.mirror_apply c, map_sub,
    map_smul, hi, smul_smul, mul_comm (R.wallForm c x)]
  abel

end BMSZ.Counting.Continuation.AV.Flag.Roots
