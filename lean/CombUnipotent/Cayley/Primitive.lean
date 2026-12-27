import CombUnipotent.Cayley.Action

/-! # The trivial summand in the kernel of the raising operator -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Action

variable (p : Action V)

theorem lower_weight {v : V} (hv : p.H v = 0) (k : ℕ) :
    p.H ((p.F^k) v) = (-(2:ℂ) * k) • (p.F^k) v := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,sub_eq_iff_eq_add'.mp (p.hf _),ih,map_smul]
    push_cast
    module

theorem descend {v : V} (h : p.H v = 0) (e : p.E v = 0) {k : ℕ} (hk : 0 < k)
    (hz : (p.F^(k+1)) v = 0) : (p.F^k) v = 0 := by
  have he := p.flip.move k v
  change (p.F^(k+1)) (p.E v) = p.E ((p.F^(k+1)) v) +
    ((k:ℂ)+1) • (-p.H ((p.F^k) v) - (k:ℂ) • (p.F^k) v) at he
  rw [e,hz,map_zero,map_zero,zero_add,p.lower_weight h,← neg_smul,← sub_smul,
    show -(-(2:ℂ)*k) - k = k by ring] at he
  have hc : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hd : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  exact (smul_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_left hc)).resolve_left hd

theorem extend {v : V} (h : p.H v = 0) (e : p.E v = 0) {k : ℕ} (hk : 0 < k)
    (hx : v ∈ range (p.E^k)) : v ∈ range (p.E^(k+1)) := by
  obtain ⟨x,hx⟩ := hx
  have he := p.move k x
  rw [show (p.E^(k+1)) x = 0 by rw [pow_succ',mul_apply_eq_comp,hx,e],
    map_zero,zero_add,hx,h,zero_sub,← neg_smul,smul_smul] at he
  have hc : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hd : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  exact ⟨(((k:ℂ)+1)*(-k))⁻¹ • p.F x, by rw [map_smul,he,inv_smul_smul₀
    (mul_ne_zero hc (neg_ne_zero.mpr hd))]⟩

variable [FiniteDimensional ℂ V]

theorem invariant {v : V} (h : p.H v = 0) (e : p.E v = 0) : p.F v = 0 := by
  obtain ⟨k,hk⟩ := p.flip.nil
  change p.F^k = 0 at hk
  suffices ∀ i, (p.F^(i+1)) v = 0 → p.F v = 0 from this k (by rw [pow_succ,hk,zero_mul]; rfl)
  intro i
  induction i with
  | zero => simp
  | succ i ih => exact fun hi ↦ ih (p.descend h e (Nat.succ_pos _) hi)

theorem trivial {v : V} (h : p.H v = 0) (e : p.E v = 0) (hx : v ∈ range p.E) : v = 0 := by
  have hh (k : ℕ) : v ∈ range (p.E^(k+1)) := by
    induction k with
    | zero => simpa using hx
    | succ k ih => exact p.extend h e (Nat.succ_pos _) ih
  obtain ⟨k,hk⟩ := p.nil
  simpa [pow_succ,hk] using hh k

end Action

end BMSZ.Cayley
