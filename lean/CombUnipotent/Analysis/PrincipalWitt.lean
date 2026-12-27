import CombUnipotent.Analysis.PrincipalModelConcrete

/-!
# The isotropic orbit and a three-term formula for the height

The middle squared length of a null vector is controlled by the two
isotropic coordinates. This allows a discrete compact Jacobian argument
without coordinates on the Bruhat cell.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt
open Real MeasureTheory

theorem size_adj (x : Quat) : size (adj x) = size x := by simp [size,adj]

theorem size_mul (x y : Quat) : size (mul x y) = size x * size y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← det_eq,← det_eq,← det_eq]
  simp [det,mul]
  ring

theorem size_skew (x : Quat) : size (skew x x) = size x ^ 2 := by
  rw [skew,size_mul,size_adj,sq]
  simp [size]

theorem size_sub_adj (x : Quat) : size (adj x - x) ≤ 4 * size x := by
  have h : ‖(adj x).1 - x.1‖ ≤ 2*‖x.1‖ := by
    simpa [adj,two_mul] using norm_sub_le (adj x).1 x.1
  have h' : ‖(adj x).2 - x.2‖ ≤ 2*‖x.2‖ := by
    simpa [adj,two_mul] using norm_sub_le (adj x).2 x.2
  simp only [size,Prod.fst_sub,Prod.snd_sub]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,pow_le_pow_left₀ (norm_nonneg _) h' 2]

theorem null_bound (v : Space) (hv : form v v = 0) :
    size v.2.1 ^ 2 ≤ 4 * size v.1 * size v.2.2 := by
  let x := mul (adj v.1) v.2.2
  have hx : adj x = mul (adj v.2.2) v.1 := by
    unfold x
    rw [adj_mul]
    simp [adj]
  have h : skew v.2.1 v.2.1 = adj x - x := by
    rw [hx,eq_sub_iff_add_eq,add_comm]
    exact sub_eq_zero.mp hv
  rw [← size_skew,h,mul_assoc]
  refine (size_sub_adj x).trans_eq ?_
  rw [show x = mul (adj v.1) v.2.2 from rfl,size_mul,size_adj]

theorem form_first : form (first e) (first e) = 0 := by
  simp [form,first,skew,mul,adj]

variable {H : Type*} [Group H] [TopologicalSpace H] {B K : Subgroup H} (D : Frame B K)

/-- Isotropy of the K-orbit of the first vector. -/
def NullOrbit : Prop := ∀ k : K, form (D.act k (first e)) (D.act k (first e)) = 0

theorem nullOrbit (hK : ∀ (k : K) u v, form (D.act k u) (D.act k v) = form u v) :
    NullOrbit D := fun k ↦ (hK k _ _).trans form_first

def orbit (k : K) := D.act (↑(k⁻¹) : H) (first e)

theorem orbit_unit (k : K) : energy (orbit D k) = 1 := by
  rw [orbit,D.compact,energy_first,size_e]

theorem orbit_null (h : NullOrbit D) (k : K) :
    size (orbit D k).2.1 ^ 2 ≤ 4 * size (orbit D k).1 * size (orbit D k).2.2 :=
  null_bound _ (h k⁻¹)

theorem radial_energy (k : K) (r : ℝ) :
    exp (-(2*D.height (k * D.a r))) =
      exp (-(2*r)) * size (orbit D k).1 + size (orbit D k).2.1 +
      exp (2*r) * size (orbit D k).2.2 := by
  have hi : D.act (D.a r)⁻¹ (orbit D k) = diagonal (-r) (orbit D k) := by
    have he : D.act (D.a r) (diagonal (-r) (orbit D k)) = orbit D k := by
      rw [D.torus,diag_mul,add_neg_cancel]
      simp [diagonal]
    calc
      _ = D.act (D.a r)⁻¹ (D.act (D.a r) (diagonal (-r) (orbit D k))) := congrArg _ he.symm
      _ = _ := by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one]; rfl
  have h := D.inverse (k * D.a r)
  rw [mul_inv_rev,map_mul,mul_apply_eq_comp,← Subgroup.coe_inv] at h
  change energy (D.act (D.a r)⁻¹ (orbit D k)) = _ at h
  rw [hi] at h
  simp only [diagonal,neg_neg,energy,size_smul,sq,← exp_add] at h
  rw [show -(2 * D.height (k * D.a r)) =
      -D.height (k * D.a r) + -D.height (k * D.a r) by ring, ← h]
  ring_nf

end BMSZ.Analysis.Principal.Model.Witt
