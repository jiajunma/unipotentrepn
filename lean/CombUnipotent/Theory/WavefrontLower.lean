import CombUnipotent.Cayley.Induction
import CombUnipotent.Orbit.FullLevi
import CombUnipotent.Orbit.LeviBound
import CombUnipotent.Analysis.IntegralThetaRank

/-! # Lower wavefront strata cannot enter the open induced shape -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

namespace WavefrontRow

open Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P)
  {N : Module.End ℂ (middle C P)} {T : Module.End ℂ V} {ys : DualPart}

/-- Every real member of the translated nilradical satisfies the
two-step rank estimate, even outside the open orbit. -/
theorem power_shift (hN : RealElement hp.adapted.space N)
    (hn : IsNilpotent N) (hT : T ∈ hp.realInductionSet N) (j : ℕ) :
    powerRank T (j+2) ≤ powerRank N j := by
  obtain ⟨l,hl⟩ := hn
  obtain ⟨N',hN',X,hX,_,he⟩ := hT
  have ho : RealOrbit hp.adapted.space N N' := hN'
  obtain ⟨hr,_,_⟩ := Parabolic.same_source ho hN hl
  have hc := nilpotent_columns hl
  have h' : HasColumns N' (jordanColumns N l) := fun i ↦ (ho.ranks i).symm.trans (hc i)
  have ht : T ∈ Levi.locus C P (jordanColumns N l) [finrank ℂ P] :=
    hp.locus_iff.mpr ⟨0,N',zero_columns rfl,hr.skew,h',X,hX,he⟩
  have hz : P.map T = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨x,hx,rfl⟩
    have h : T.restrict ht.2.invariant = 0 := by simpa using ht.2.block.kill
    exact congrArg Subtype.val (DFunLike.congr_fun h ⟨x,hx⟩)
  have h := (Levi.bound ht.1 P 1 j 1).1
  rw [show 1+(j+1) = j+2 by omega,pow_one,hz,finrank_bot,zero_add,add_zero] at h
  exact h.trans_eq ((ht.2.residual j).trans (hc j).symm)

/-- The first three columns may be changed by parity collapse. All
higher powers in the induced shape recover the positive powers of
the original middle operator. -/
theorem top_requires_top {s : Kind} (hN : RealElement hp.adapted.space N)
    (hb : Below N ys) (hd : finrank ℂ (middle C P) = ys.sum)
    (hT : T ∈ hp.realInductionSet N)
    (hc : HasColumns T (induceComplex s (finrank ℂ P) ys)) : HasColumns N ys := by
  have hn : IsNilpotent N := by
    have h := hb ys.length
    rw [List.drop_length,List.sum_nil,Nat.le_zero] at h
    exact ⟨_,LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)⟩
  intro j
  cases j with
  | zero => rw [rank_zero,List.drop_zero,hd]
  | succ j =>
    have ht := power_shift hp hN hn hT (j+1)
    rw [hc] at ht
    exact le_antisymm (hb _) (by
      simpa only [induceComplex,Orbit.induce,Triple.cols,List.drop_succ_cons,List.drop_tail]
        using ht)

end WavefrontRow
end BMSZ.Theory
