import CombUnipotent.Cayley.GenuineHalf

/-! # The normalized character in (9.16) on the matrix stabilizer and its Levi factor -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}
namespace Lift
variable {a b : V ≃ₗ[ℂ] V} {i j : G}

open PolarOrbit.Graded

variable {x : Module.End ℂ V} (hc : Correction p η) (e : Datum p x)

def toCompact (C : ClassicalSpace V) (x : Module.End ℂ V) :
    isotropy C x →* C.complexK :=
  Subgroup.inclusion fun _ h ↦ h.1

def normalized (hc : Correction p η) (e : Datum p x) : isotropy C x →* ℂ :=
  e.twist * (PolarOrbit.Graded.Levi.powerDet C 1 (-hc.choose)).comp (toCompact C x)

theorem normalized_apply (u : isotropy C x) :
    normalized hc e u = e.twist u * (gradeDet C u.val 1 ^ hc.choose)⁻¹ := by
  change e.twist u * gradeDet C u.val 1 ^ (-hc.choose) = _
  rw [zpow_neg]

theorem descent (i : G) (hi : PolarOrbit.Central C x (p.rep i)) :
    e.action i / η i = normalized hc e ⟨p.rep i,p.compact i,hi⟩ := by
  rw [Datum.action,unvacuum,dite_eq_left hi,normalized_apply]
  have h := hc.choose_spec i
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc,← mul_inv,h]

include hc in
theorem matrix_independent (i j : G) (hi : PolarOrbit.Central C x (p.rep i))
    (hj : PolarOrbit.Central C x (p.rep j)) (he : p.rep i = p.rep j) :
    e.action i / η i = e.action j / η j := by
  rw [descent hc e i hi,descent hc e j hj]
  exact congrArg _ (Subtype.ext he)

def matrix (t : Normal C) : Central t →* isotropy C t.X :=
  Subgroup.inclusion fun u h ↦ ⟨h.1,polar (t := t) ⟨u,h⟩⟩

theorem normalized_trivial (e : Datum p t.X) (u : Central t) (hu : u ∈ kernel t) :
    normalized hc e (matrix t u) = 1 := by
  have hd : gradeDet C u.val 1 = 1 := by
    have h := projected_det u
    rw [MonoidHom.mem_ker.mp hu,Subgroup.coe_one] at h
    exact h.trans (detOn_id (fun _ _ ↦ rfl))
  rw [normalized_apply,e.polynomial.trivial (unipotent hu)]
  change 1 * (gradeDet C u.val 1 ^ _)⁻¹ = 1
  rw [hd,one_zpow,inv_one,mul_one]

theorem normalized_factors (e : Datum p t.X) (u : Central t) :
    normalized hc e (matrix t u) =
      normalized hc e (matrix t (sectionMap t (projection t u))) := by
  let v := sectionMap t (projection t u)
  have hk : u * v⁻¹ ∈ kernel t := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show projection t v = _ from retract _,mul_inv_cancel]
  conv_lhs => rw [← inv_mul_cancel_right u v,map_mul,map_mul,normalized_trivial hc e _ hk,one_mul]

theorem descended_action (e : Datum p t.X) (i : point p t) :
    e.action i.val / η i.val =
      normalized hc e (matrix t (sectionMap t (projection t (forget p t i)))) :=
  by
    have hi : PolarOrbit.Central C t.X (p.rep i.val) := polar (forget p t i)
    rw [descent hc e i.val hi]
    exact normalized_factors hc e (forget p t i)

end Lift

end Levi

end BMSZ.Cayley
