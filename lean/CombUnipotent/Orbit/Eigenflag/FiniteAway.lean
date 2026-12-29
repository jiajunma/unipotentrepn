import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Module finiteness from ordinary numerators on a principal open -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {r : R}

/-- Finite generation after localizing is witnessed by a finitely
generated module of ordinary numerators with varying denominators. -/
theorem finite_away_of_clear {M : Submodule R A} (hm : M.FG)
    (hc : ∀ a : A, ∃ n : ℕ, r ^ n • a ∈ M) :
    (Localization.awayMap (algebraMap R A) r).Finite := by
  let S := Localization.Away r
  let B := Localization.Away (algebraMap R A r)
  let i := algebraMap R S
  let j := algebraMap A B
  let g := Localization.awayMap (algebraMap R A) r
  let _ := g.toAlgebra
  have he (x : R) : g (i x) = j (algebraMap R A x) := IsLocalization.map_eq _ x
  change Module.Finite S B
  obtain ⟨T,hT,rfl⟩ := Submodule.fg_def.mp hm
  let N := Submodule.span S (j '' T)
  have hs (a : A) (ha : a ∈ Submodule.span R T) : j a ∈ N := by
    induction ha using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (Set.mem_image_of_mem j hx)
    | zero => rw [map_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
    | smul x y _ hy =>
      rw [Algebra.smul_def,map_mul,← he]
      exact N.smul_mem (i x) hy
  have hu : IsUnit (i r) := IsLocalization.Away.algebraMap_isUnit r
  apply Module.finite_def.mpr
  refine Submodule.fg_def.mpr ⟨_,hT.image j,eq_top_iff.mpr ?_⟩
  intro b _
  obtain ⟨l,a,ha⟩ := IsLocalization.Away.surj (algebraMap R A r) b
  obtain ⟨n,hn⟩ := hc a
  have hp := hs _ hn
  apply (N.smul_mem_iff_of_isUnit (hu.pow l)).mp
  apply (N.smul_mem_iff_of_isUnit (hu.pow n)).mp
  change g (i r ^ n) * (g (i r ^ l) * b) ∈ N
  rw [map_pow,map_pow,he,mul_comm _ b,ha]
  rw [Algebra.smul_def,map_mul,map_pow,map_pow] at hp
  exact hp

end BMSZ.Orbit.Eigenflag
