import CombUnipotent.Theory.GoodParameterKernel

/-! # Invariant central generators and the square of the Pfaffian -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

open Analysis.SectionTen Annihilator Central TypeAPacket

variable {D : LocalData} {S : Stage} (P : Central.Parameters D S)
  {E : Type} [AddCommGroup E] [Module ℂ E]
  {d : S.R →ₐ[ℂ] Module.End ℂ E}

theorem equations :
    P.F.Equations P.χ (ideal d) ↔
      Infinitesimal d S.center.incl (S.center.character S.rows) := by
  constructor
  · intro h i v
    have hv := mem.mp (h i) v
    rw [relation,P.input,P.eval,map_sub,LinearMap.sub_apply,AlgHom.commutes,sub_eq_zero] at hv
    exact hv
  intro h i
  apply mem.mpr
  intro v
  rw [relation,P.input,P.eval,map_sub,LinearMap.sub_apply,AlgHom.commutes,sub_eq_zero]
  exact h i v

theorem fixed_of_full (h : Infinitesimal d (Subalgebra.center ℂ S.R).val P.χ) :
    Infinitesimal d S.center.incl (S.center.character S.rows) :=
  (equations P).mp fun i ↦ relation_mem ((over_iff _ d).mpr h) (P.F.inv i)

theorem pfaffian_squared (w : P.χ P.F.w = 0)
    (h : Infinitesimal d S.center.incl (S.center.character S.rows)) :
    P.F.w.val * P.F.w.val ∈ ideal d := by
  have H := P.F.product ((equations P).mpr h)
  simpa only [relation,P.F.other_w,w,neg_zero,map_zero,sub_zero] using H

theorem full_of_pfaffian (w : P.χ P.F.w = 0)
    (h : Infinitesimal d S.center.incl (S.center.character S.rows))
    (hw : P.F.w.val ∈ ideal d) :
    Infinitesimal d (Subalgebra.center ℂ S.R).val P.χ := by
  apply (over_iff _ d).mp
  exact P.F.over ((equations P).mpr h) (by simpa only [relation,w,map_zero,sub_zero] using hw)

end BMSZ.Theory.GoodParameter
