import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! # The annihilator after localization at a minimal prime
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]

theorem map_annihilator (S : Submonoid B) :
    (Module.annihilator B M).map (algebraMap B (Localization S)) ≤
      Module.annihilator (Localization S) (LocalizedModule S M) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro r hr
  apply Module.mem_annihilator.mpr
  intro z
  induction z using LocalizedModule.induction_on with
  | _ m s =>
    change algebraMap B (Localization S) r • LocalizedModule.mk m s = 0
    rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk,
      Module.mem_annihilator.mp hr, LocalizedModule.zero_mk]

theorem minimal_radical (p : Ideal B) [p.IsPrime] (I : Ideal B) (hp : p ∈ I.minimalPrimes)
    (hb : I ≤ (Module.annihilator B M).radical) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) ≤
      (Module.annihilator (Localization.AtPrime p) (LocalizedModule p.primeCompl M)).radical := by
  let A := Localization.AtPrime p
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p A,
    ← IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes A p I hp]
  apply Ideal.radical_le_radical_iff.mpr
  exact (Ideal.map_mono hb).trans ((Ideal.map_radical_le (algebraMap B A)).trans
    (Ideal.radical_mono (map_annihilator (M := M) p.primeCompl)))

end BMSZ.AC.Orbit
