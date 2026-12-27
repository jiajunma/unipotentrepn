import CombUnipotent.Analysis.IntegralInfinitesimalArc

/-! # Polynomial rank-preserving arcs from rank-one endomorphisms -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Infinitesimal
open Module LinearMap BMSZ.Orbit MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T B : Module.End ℂ V}
  {xs : DualPart}

variable {a b q : Module.End ℂ V} {c : ℂ}

theorem sandwich (T : Module.End ℂ V) (h : b*a = c • (1 : Module.End ℂ V)) (n : ℕ) :
    (a*T*b)^(n+1) = c^n • (a*T^(n+1)*b) := by
  induction n with
  | zero => rw [pow_one,pow_one,pow_zero,one_smul]
  | succ n ih =>
    rw [pow_succ _ (n+1),ih,smul_mul_assoc,← mul_assoc _ (a*T),← mul_assoc _ a,
      mul_assoc _ b a,h,mul_smul_comm,mul_one,smul_mul_assoc,smul_mul_assoc,smul_smul,
      ← pow_succ,mul_assoc a (T^(n+1)) T,← pow_succ _ (n+1)]

theorem below_sandwich [FiniteDimensional ℂ V] (ht : Below T xs)
    (h : b*a = c • (1 : Module.End ℂ V)) : Below (a*T*b) xs := by
  rintro (_|n)
  · simpa only [Orbit.rank_zero] using (ht 0 : powerRank T 0 ≤ _)
  rw [powerRank,sandwich T h]
  apply le_trans _ (ht (n+1))
  exact rank_through (((T^(n+1)).rangeRestrict).comp b)
    ((c^n • a).comp (T^(n+1)).range.subtype)

theorem factor (hq : q*q = c • q) (t : ℂ) :
    (1 + t • (c • 1 - q)) * (1 + t • q) = (1 + t*c) • (1 : Module.End ℂ V) := by
  rw [add_mul,one_mul,smul_mul_assoc,mul_add,mul_one,mul_smul_comm,sub_mul,smul_mul_assoc,
    one_mul,hq,sub_self,smul_zero,add_zero,smul_sub,smul_smul,add_smul,one_smul]
  abel

theorem expand_arc (q T : Module.End ℂ V) (c t : ℂ) :
    T + t • ((q*T-T*q)+c • T) + t^2 • (q*T*(c • 1-q)) =
    (1+t • q)*T*(1 + t • (c • 1-q)) := by
  rw [add_mul,one_mul,smul_mul_assoc,add_mul T,mul_add T,mul_one,mul_smul_comm,mul_sub T,
    mul_smul_comm,mul_one,smul_mul_assoc,mul_add,mul_one,mul_smul_comm,smul_add,smul_smul,
    pow_two,smul_add,smul_sub,smul_sub]
  simp only [smul_smul]
  abel

theorem point_affine (T B P : Module.End ℂ V) (t : ℂ) :
    point (T + t • B + t^2 • P) = point T + t • point B + t^2 • point P := by
  ext l
  simp [point]

variable [FiniteDimensional ℂ V]

theorem rank_one (ht : Below T xs) (hq : q*q = c • q) {p : Poly V}
    (hp : p ∈ rankIdeal Set.univ xs) :
    direction (point T) (point (q*T - T*q)) p = 0 := by
  have hh (r : Module.End ℂ V) (hr : r*r = c • r) :
      direction (point T) (point ((r*T - T*r) + c • T)) p = 0 := by
    apply direction_arc (w := point (r*T*(c • 1-r)))
    intro t
    rw [← point_affine,expand_arc]
    exact hp _ (Set.mem_univ _) (below_sandwich ht (factor hr t))
  have hz := hh 0 (by simp)
  rw [zero_mul,mul_zero,sub_zero,zero_add] at hz
  have h := hh q hq
  rwa [show point ((q*T-T*q)+c • T) = point (q*T-T*q) + point (c • T) by
        ext l; simp [point],direction_add,hz,add_zero] at h

end BMSZ.Analysis.SectionTen.Moment.Infinitesimal
