import CombUnipotent.Analysis.OpenCellCompactQuadraticLocal

/-! # Characters modulo the positive scalar direction -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  {M : Type*} [CommMonoid M] (ψ : P →* M)

def related (x y : D.levi) : Prop :=
  ∃ (p q : P) (c : ℝ), 0 < c ∧ ψ p = ψ q ∧ x = c • S.A p ∧ y = S.A q

def scalar (x : D.levi) : Prop := ∃ (p : P) (c : ℝ), 0 < c ∧ ψ p = 1 ∧ x = c • S.A p

theorem A_mul (p q : P) : S.A (p*q) = D.left (S.A p) (S.A q) := Subtype.ext (S.top_mul _ _)

theorem A_one : S.A 1 = D.eye := Subtype.ext S.top_one

theorem A_onto (x : D.levi) (hu : IsUnit x.val) : ∃ p, S.A p = x := by
  have hm : (x,(0:D.rad)) ∈ Set.range S.coord := by rw [S.range_coord]; exact hu
  obtain ⟨p,hp⟩ := hm
  exact ⟨p,(Prod.mk.inj hp).1⟩

theorem related_mul (x y z w : D.levi) (h : S.related ψ x y) (k : S.related ψ z w) :
    S.related ψ (D.left x z) (D.left y w) := by
  obtain ⟨p,q,c,hc,hpq,rfl,rfl⟩ := h
  obtain ⟨u,v,d,hd,huv,rfl,rfl⟩ := k
  refine ⟨p*u,q*v,c*d,mul_pos hc hd,by rw [map_mul,map_mul,hpq,huv],?_,(S.A_mul q v).symm⟩
  apply Subtype.ext
  change (c • S.top p)*(d • S.top u) = (c*d) • S.top (p*u)
  rw [S.top_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem related_conj (A X : D.levi) (hu : IsUnit A.val) :
    ∀ᶠ t : ℝ in 𝓝 0, S.related ψ (D.eye+t • D.left A X) (D.eye+t • D.right A X) := by
  obtain ⟨p,rfl⟩ := S.A_onto A hu
  filter_upwards [D.near_unit (D.right (S.A p) X)] with t ht
  obtain ⟨q,hq⟩ := S.A_onto _ ht
  refine ⟨p*q*p⁻¹,q,1,one_pos,?_,?_,hq.symm⟩
  · rw [map_mul,map_mul,mul_comm (ψ p),mul_assoc,← map_mul ψ p,mul_inv_cancel,map_one,mul_one]
  · rw [one_smul,S.A_mul,S.A_mul,hq]
    apply Subtype.ext
    change 1 + t • (S.top p * X.val) =
      S.top p * (1 + t • (X.val * S.top p)) * S.top p⁻¹
    rw [mul_add,mul_one,add_mul,← S.top_mul p p⁻¹,mul_inv_cancel,S.top_one,
      mul_smul_comm,smul_mul_assoc,mul_assoc,mul_assoc,← S.top_mul,mul_inv_cancel,
      S.top_one,mul_one]
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
