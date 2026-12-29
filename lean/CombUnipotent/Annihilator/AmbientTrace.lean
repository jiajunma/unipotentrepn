import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Solvability detected by the ambient trace

A commutator kills a common weight space. Passing to the quotient
proves trace vanishing by induction. For the converse, apply the
trace criterion to the derived Lie algebra acting on the whole
space and then restrict the nilpotent adjoint operators.
-/

namespace BMSZ.Counting.Continuation.AV

open LieModule

private theorem isNilpotent_mul_commutator (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSolvable L] (x y z : L) (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      [LieRingModule L V] [LieModule ℂ L V], Module.finrank ℂ V = n →
      _root_.IsNilpotent (toEnd ℂ L V x * toEnd ℂ L V ⁅y, z⁆) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ _ _ hn
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨1, Subsingleton.elim _ _⟩
    obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable ℂ L V
    let N := weightSpace V χ
    let : Nontrivial N.toSubmodule := hχ
    have hpos : 0 < Module.finrank ℂ N.toSubmodule := Module.finrank_pos
    have hlt : Module.finrank ℂ (V ⧸ N) < n := by
      change Module.finrank ℂ (V ⧸ N.toSubmodule) < n
      have hadd := N.toSubmodule.finrank_quotient_add_finrank
      omega
    let A := toEnd ℂ L V x * toEnd ℂ L V ⁅y, z⁆
    let B := toEnd ℂ L (V ⧸ N) x * toEnd ℂ L (V ⧸ N) ⁅y, z⁆
    let q := LieSubmodule.Quotient.mk' N
    have hq (v : V) : q (A v) = B (q v) := by
      rfl
    have hpow (k : ℕ) (v : V) : q ((A ^ k) v) = (B ^ k) (q v) := by
      induction k with
      | zero => simp
      | succ k hk =>
        rw [pow_succ' A, pow_succ' B, mul_apply_eq_comp A, mul_apply_eq_comp B, hq, hk]
    obtain ⟨k, hk⟩ : _root_.IsNilpotent B := ih _ hlt (V ⧸ N) rfl
    change _root_.IsNilpotent A
    refine ⟨k + 1, ?_⟩
    ext v
    have hv : (A ^ k) v ∈ N := by
      apply (LieSubmodule.Quotient.mk_eq_zero N).mp
      change q ((A ^ k) v) = 0
      rw [hpow, hk, LinearMap.zero_apply]
    have hw := (mem_weightSpace (χ : L → ℂ) ((A ^ k) v)).mp hv
    have hcomm : ⁅⁅y, z⁆, (A ^ k) v⁆ = 0 := by
      rw [lie_lie, hw z, hw y, lie_smul, lie_smul, hw y, hw z,
        smul_comm (χ z) (χ y), sub_self]
    rw [pow_succ', mul_apply_eq_comp A, LinearMap.zero_apply]
    change ⁅x, ⁅⁅y, z⁆, (A ^ k) v⁆⁆ = 0
    rw [hcomm, lie_zero]

theorem trace_commutator_zero (L V : Type) [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsSolvable L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] (x y z : L) :
    LieModule.traceForm ℂ L V x ⁅y, z⁆ = 0 := by
  change LinearMap.trace ℂ V (toEnd ℂ L V x * toEnd ℂ L V ⁅y, z⁆) = 0
  apply _root_.IsNilpotent.eq_zero
  apply LinearMap.isNilpotent_trace_of_isNilpotent
  exact isNilpotent_mul_commutator L x y z (Module.finrank ℂ V) V rfl


open LieAlgebra

private theorem solvable_of_solvable_derived (A : Type) [LieRing A] [LieAlgebra ℂ A]
    (h : LieAlgebra.IsSolvable (derivedSeries ℂ A 1)) :
    LieAlgebra.IsSolvable A := by
  let := h
  obtain ⟨k, hk⟩ := IsSolvable.solvable ℂ (derivedSeries ℂ A 1)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  refine IsSolvable.mk (R := ℂ) (k := k + 1) ?_
  rw [derivedSeries_def, derivedSeriesOfIdeal_add]
  exact hk

theorem solvable_of_ambient_trace (L : Type) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (c : LieSubalgebra ℂ L)
    (h : ∀ x y z : c, killingForm ℂ L x.val ⁅y.val,z.val⁆ = 0) :
    LieAlgebra.IsSolvable c := by
  let J := derivedSeries ℂ c 1
  let K := derivedSeries ℂ J 1
  have tf : LieModule.traceForm ℂ J L = 0 := by
    ext x y
    let f : c →ₗ[ℂ] ℂ :=
      (killingForm ℂ L x.val.val).comp c.subtype
    have hle : (derivedSeries ℂ c 1 : Submodule ℂ c) ≤ LinearMap.ker f := by
      rw [coe_derivedSeries_one_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨u, v, rfl⟩
      exact h x.val u v
    exact hle y.property
  have hn : LieModule.IsNilpotent K L :=
    LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero tf
  have : LieRing.IsNilpotent K := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
    intro x
    apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad
      (K : LieSubalgebra ℂ J) (x := x)
    apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad
      (J : LieSubalgebra ℂ c) (x := x.val)
    apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad c (x := x.val.val)
    exact (LieModule.isNilpotent_iff_forall' (R := ℂ)).mp hn x
  exact solvable_of_solvable_derived c (solvable_of_solvable_derived J
    (inferInstance : LieAlgebra.IsSolvable K))


theorem LieData.solvable_iff_killing {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (c : LieSubalgebra ℂ L) :
    LieAlgebra.IsSolvable c ↔
      ∀ x y z : c, killingForm ℂ L x.val ⁅y.val, z.val⁆ = 0 := by
  refine ⟨fun _ x y z ↦ ?_, solvable_of_ambient_trace L c⟩
  exact trace_commutator_zero c L x y z

end BMSZ.Counting.Continuation.AV
