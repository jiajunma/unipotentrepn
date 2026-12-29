import CombUnipotent.AC.OrthogonalThird
import CombUnipotent.Annihilator.HarishChandra
import Mathlib.Algebra.Lie.Semisimple.Lemmas

/-! # Irreducibility of the natural classical Lie action outside the small orthogonal cases -/

noncomputable section
namespace BMSZ.AC.ClassicalOrbit
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
  [FiniteDimensional ℂ V]

open Growth

abbrev data (Q : ClassicalSpace V) : LieData where
  L := matrixLie Q

def CentralRadical (Q : ClassicalSpace V) : Prop := (data Q).Reductive

omit [FiniteDimensional ℂ V] in
theorem pairs {x : V} (hx : x ≠ 0) (Q : ClassicalSpace V) :
    ∃ u, Q.B u x ≠ 0 := by
  by_contra! h
  exact hx (Q.nondegenerate.2 _ h)

omit [FiniteDimensional ℂ V] in
theorem contains_perp {U : LieSubmodule ℂ (matrixLie Q) V} {x : V}
    (hx : x ∈ U) (h : x ≠ 0) {v : V} (hv : Q.B v x = 0) : v ∈ U := by
  obtain ⟨u,hu⟩ := pairs h Q
  have he : (elementary Q v u).val x ∈ U := U.lie_mem (x := elementary Q v u) hx
  rw [elementary_apply,hv,zero_smul,smul_zero,sub_zero] at he
  exact (U.toSubmodule.smul_mem_iff hu).mp he

omit [FiniteDimensional ℂ V] in
theorem third (Q : ClassicalSpace V) (hd : 2 < finrank ℂ V) (x y : V) :
    ∃ v : V, v ≠ 0 ∧ Q.B v x = 0 ∧ Q.B v y = 0 := by
  let l := (Q.B.flip x).prod (Q.B.flip y)
  have hk : l.ker ≠ ⊥ := by
    intro h
    have he := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [finrank_prod,finrank_self] at he
    exact hd.not_ge he
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have he := LinearMap.mem_ker.mp hv
  exact ⟨v,hn,congrArg Prod.fst he,congrArg Prod.snd he⟩

/-- For each target vector choose a nonzero vector perpendicular to
it and to the original vector in the submodule. -/
theorem irreducible_large (hd : 2 < finrank ℂ V) (Q : ClassicalSpace V) :
    LieModule.IsIrreducible ℂ (matrixLie Q) V := by
  have := (finrank_pos_iff (R := ℂ) (M := V)).mp (by omega)
  refine LieModule.IsIrreducible.mk fun U hu ↦ ?_
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U.toSubmodule ≠ ⊥ from fun e ↦ hu (LieSubmodule.toSubmodule_injective e))
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨v,hv,hxv,hyv⟩ := third Q hd x y
  exact contains_perp (U := U) (contains_perp (U := U) hx hn hxv) hv
    (by rw [Q.B_swap v y,hyv,mul_zero])

omit [FiniteDimensional ℂ V] in
theorem irreducible_alternating [Nontrivial V] (h : Q.ε = -1) :
    LieModule.IsIrreducible ℂ (matrixLie Q) V := by
  refine LieModule.IsIrreducible.mk fun U hu ↦ ?_
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U.toSubmodule ≠ ⊥ from fun e ↦ hu (LieSubmodule.toSubmodule_injective e))
  apply eq_top_iff.mpr
  intro y _
  by_cases hy : Q.B y x = 0
  · exact contains_perp (U := U) hx hn hy
  have he : (elementary Q y y).val x ∈ U := U.lie_mem (x := elementary Q y y) hx
  rw [elementary_apply,h,neg_smul,one_smul,sub_neg_eq_add,← two_smul ℂ] at he
  exact (U.toSubmodule.smul_mem_iff hy).mp
    ((U.toSubmodule.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp he)

end BMSZ.AC.ClassicalOrbit
