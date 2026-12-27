import CombUnipotent.Theory.MixedParameterMiddle

/-! # Reality of the contragredient action on the opposite isotropic space -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Module LinearMap ClassicalSpace Orbit.Isotropic
variable {S : Stage} {P : Submodule ℂ S.V} (hp : Isotropic S.space P)
  (g : stabilizer S P)


theorem surjective_J : Function.Surjective hp.real.op := by
  intro x
  obtain ⟨y,hy⟩ := S.space.J_surjective x.val
  have he : S.space.J y ∈ P := hy.symm ▸ x.property
  have ha := hp.real _ he
  have hn : S.space.ε * S.space.d ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one S.space.ε_sq)
      (left_ne_zero_of_mul_eq_one S.space.d_sq)
  rw [S.space.J_sq,P.smul_mem_iff hn] at ha
  exact ⟨⟨y,ha⟩,Subtype.ext hy⟩

theorem pair_J (x : P) (y : Isotropic.opposite S.space P) :
    pair S.space P (hp.real.op x) (hp.partner.real.op y) = conj (pair S.space P x y) :=
  S.space.B_J x.val y.val

variable (a : centralizing hp.real.op)

theorem partner_real (w : Isotropic.opposite S.space P) :
    hp.partner.real.op (hp.partnerAction a.val w) =
      hp.partnerAction a.val (hp.partner.real.op w) := by
  apply hp.dualPartner.injective
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := a.val.surjective x
  obtain ⟨x,rfl⟩ := surjective_J hp x
  change pair S.space P (a.val (hp.real.op x)) (hp.partner.real.op (hp.partnerAction a.val w)) =
    pair S.space P (a.val (hp.real.op x)) (hp.partnerAction a.val (hp.partner.real.op w))
  rw [hp.partner_action,← a.property,pair_J hp,pair_J hp,hp.partner_action]

end Flag

end BMSZ.Theory.MixedParameter
