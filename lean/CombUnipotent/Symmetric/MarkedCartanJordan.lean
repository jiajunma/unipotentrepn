import Mathlib.Algebra.Lie.AdjointAction.Basic
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.JordanChevalley

/-!
# The zero root and the semisimple parts of a Cartan subalgebra of End(V)

Use the generalized zero root space for the adjoint representation. For each
member of the Cartan subalgebra its semisimple part commutes with the entire
subalgebra. Conversely a map commuting with all these parts belongs to the
generalized zero root space. This uses no rank or diagonalizability hypothesis
on the subalgebra.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Module.End LieAlgebra Algebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] (H : LieSubalgebra K (End K V)) [H.IsCartanSubalgebra]

theorem zero_root (z : End K V) :
    z ∈ H ↔ ∀ a : H, z ∈ (ad K _ a.val).maxGenEigenspace 0 := by
  rw [← LieSubalgebra.mem_toLieSubmodule, ← rootSpace_zero_eq, LieModule.mem_genWeightSpace]
  simp only [mem_maxGenEigenspace]
  rfl

theorem commute_iff (a z : End K V) :
    Commute a z ↔ ad K _ a z = 0 := by
  change a * z = z * a ↔ a * z - z * a = 0
  exact sub_eq_zero.symm

theorem of_commuting {z : End K V} (h : ∀ a : H, Commute a.val z) : z ∈ H := by
  rw [zero_root]
  intro a
  exact (mem_maxGenEigenspace _ _ _).mpr ⟨1, by
    rw [zero_smul, sub_zero, pow_one, ← commute_iff]
    exact h a⟩

theorem part_central {a s : End K V} (ha : a ∈ H)
    (hs : s.IsSemisimple) (hc : Commute a s) (hn : IsNilpotent (a - s))
    {z : End K V} (hz : z ∈ H) : Commute s z := by
  have hh : IsNilpotent (ad K _ a - ad K _ s) := by
    rw [← map_sub]
    exact ad_nilpotent_of_nilpotent hn
  have hz' : z ∈ (ad K _ a).genEigenspace 0 ⊤ := (zero_root H z).mp hz ⟨a, ha⟩
  apply (commute_iff s z).mpr
  have he := apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hz'
    (commute_ad_of_commute hc)
    (isFinitelySemisimple_iff_isSemisimple.mpr (ad_isSemisimple_of_isSemisimple hs)) hh
  exact he.trans (zero_smul _ _)

theorem semisimple_central {s : End K V} (h : s ∈ H) (hs : s.IsSemisimple)
    {z : End K V} (hz : z ∈ H) : Commute s z :=
  part_central H h hs (Commute.refl _) (by rw [sub_self]; exact IsNilpotent.zero) hz

theorem decomposition (a : H) :
    ∃ s ∈ H, s.IsSemisimple ∧ Commute a.val s ∧ IsNilpotent (a.val - s) := by
  obtain ⟨n, _, s, hsp, hn, hs, he⟩ := a.val.exists_isNilpotent_isSemisimple
  have hc : Commute a.val s := Algebra.commute_of_mem_adjoin_self hsp
  have hd : IsNilpotent (a.val - s) := by rwa [he, add_sub_cancel_right]
  exact ⟨s, of_commuting H (fun z ↦ (part_central H a.property hs hc hd z.property).symm),
    hs, hc, hd⟩

theorem centralizer_iff (z : End K V) :
    z ∈ H ↔ ∀ s ∈ H, s.IsSemisimple → Commute s z := by
  constructor
  · exact fun hz _ h hs ↦ semisimple_central H h hs hz
  · intro h
    rw [zero_root]
    intro a
    obtain ⟨s, hs, hss, hc, hn⟩ := decomposition H a
    have hm : Commute (ad K _ a.val) (ad K _ s) := commute_ad_of_commute hc
    have hn' : IsNilpotent (ad K _ a.val - ad K _ s) := by
      rw [← map_sub]
      exact ad_nilpotent_of_nilpotent hn
    obtain ⟨k, hk⟩ := hn'
    have hz := (commute_iff s z).mp (h s hs hss)
    have he (i : ℕ) : (ad K _ a.val ^ i) z = ((ad K _ a.val - ad K _ s) ^ i) z := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have hh : ad K _ s ((ad K _ a.val ^ i) z) = 0 := by
          rw [← mul_apply_eq_comp, (hm.symm.pow_right i).eq, mul_apply_eq_comp, hz, map_zero]
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
          ← ih, LinearMap.sub_apply, hh, sub_zero]
    exact (mem_maxGenEigenspace _ _ _).mpr ⟨k, by rw [zero_smul, sub_zero, he, hk]; rfl⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
