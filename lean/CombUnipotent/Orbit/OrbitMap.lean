import CombUnipotent.Orbit.ClassCycles
import CombUnipotent.Orbit.AmbientInduction

/-! # The integral induction map on real conjugacy classes -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Analysis SYD RealClasses Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P) {s : Kind} {xs : DualPart}
  {N : Module.End ℂ (middle C P)} {L : Submodule ℂ (middle C P)} {Y : Module.End ℂ V}

/-- A linear map of cycles indexed by actual conjugacy classes.
Its support and coefficients on the representative locus are
verified below for any choice of the slice. -/
def orbitMap (s : Kind) (xs : DualPart) :
    OrbitCycle hp.adapted.space xs →ₗ[ℤ] OrbitCycle C (induceComplex s (finrank ℂ P) xs) :=
  decode.comp ((inductionMap s (finrank ℂ P)).comp encode)

theorem encode_map (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hb : second xs ≤ finrank ℂ P) (m : OrbitCycle hp.adapted.space xs) :
    encode (hp.orbitMap s xs m) = inductionMap s (finrank ℂ P) (encode m) := by
  apply encode_decode hs
  rw [hp.signature]
  exact (encode_over (hp.adapted.row hs) m).induce hk hb (hp.even hs)

/-- Distinct integral cycles over this shape remain distinct under
induction, even in the presence of cancellations. -/
theorem orbitMap_injective (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hb : second xs ≤ finrank ℂ P) : Function.Injective (hp.orbitMap s xs) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro m hm
  by_contra hne
  have hc : encode m ≠ 0 := fun h ↦ hne (encode_injective (h.trans (map_zero _).symm))
  have hn := (encode_over (hp.adapted.row hs) m).induce_ne_zero hk hb (hp.even hs) hc
  exact hn ((hp.encode_map hs hk hb m).symm.trans (by rw [hm,map_zero]))

theorem encoded_basis (hn : RealElement hp.adapted.space N) (hc : HasColumns N xs)
    (hs : RowType C s 0) (hk : 0 < finrank ℂ P) (hb : second xs ≤ finrank ℂ P)
    (hL : Slice hp.adapted.space N L) :
    hp.AmbientCycle s N xs.length L
      (encode (hp.orbitMap s xs (Finsupp.single (ofMatrix hn hc) 1))) := by
  rw [hp.encode_map hs hk hb,encode_single,hp.ambient_iff]
  exact (hp.wittData.matrix_cycle (hp.adapted.row hs) hn hc.kill hk
    (by rwa [dim_radical_ker hn.skew hc]) hL).mpr rfl

variable {hp}

theorem Presents.columns (hr : hp.Presents s N L Y) (hc : HasColumns N xs) :
    HasColumns Y (induceComplex s (finrank ℂ P) xs) := by
  obtain ⟨A,T,h,_,he⟩ := hr
  exact (Jordan.similar_iff (h.columns hc)).mp ⟨hp.coordinates,he⟩

end BMSZ.Orbit.Isotropic
