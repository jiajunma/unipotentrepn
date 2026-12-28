import CombUnipotent.Theory.SiegelInvariantCentral

/-! # Schur comparison on a finite compact submodule -/

noncomputable section

namespace BMSZ.Theory.SiegelOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ}


variable {χ : R.native.K →* ℂ} {V : Submodule ℂ L.X}
    {f g : End ℂ L.X} {C : Components L χ}

variable (hv : TypeOf L χ V) (hf : Equivariant L χ f)
    (hg : Equivariant L χ g) (hn : V.map f ≠ ⊥)

include hv hf

theorem subkernel : StableUnder L χ (V ⊓ f.ker) := by
  intro k hk v h
  refine ⟨hv.stable _ hk _ h.1,LinearMap.mem_ker.mpr ?_⟩
  rw [hf k hk,LinearMap.mem_ker.mp h.2,map_zero]

theorem vanish (v : L.X) (hm : v ∈ V) (hx : v ≠ 0) (hz : f v = 0) : ∀ w ∈ V, f w = 0 := by
  have h : V ⊓ f.ker ≠ ⊥ :=
    (V ⊓ f.ker : Submodule ℂ L.X).ne_bot_iff.mpr ⟨v,⟨hm,LinearMap.mem_ker.mpr hz⟩,hx⟩
  exact fun _ hw ↦ LinearMap.mem_ker.mp (hv.simple _ inf_le_left (subkernel hv hf) h hw).2

include hn

theorem faithful : Function.Injective (f.domRestrict V) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  by_contra ne
  have he := vanish hv hf v.val v.prop (fun e ↦ ne (Subtype.ext e)) h
  apply hn
  apply le_bot_iff.mp
  rintro _ ⟨w,hw,rfl⟩
  exact he _ hw

include hg in
theorem schur (hi : V.map g ≤ V.map f) :
    ∃ c : ℂ, ∀ v ∈ V, g v = c • f v := by
  let := hv.finite
  let : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hv.nonzero
  let e := LinearEquiv.ofInjective (f.domRestrict V) (faithful hv hf hn)
  have hh (v : V) : g v.val ∈ LinearMap.range (f.domRestrict V) := by
    rw [LinearMap.range_domRestrict]
    exact hi (Submodule.mem_map_of_mem v.prop)
  let t : End ℂ V := e.symm.toLinearMap.comp ((g.domRestrict V).codRestrict _ hh)
  obtain ⟨c,hc⟩ := t.exists_eigenvalue
  obtain ⟨v,hv'⟩ := hc.exists_hasEigenvector
  have he : g v.val = c • f v.val := by
    have hx := congrArg e hv'.apply_eq_smul
    change e (e.symm _) = e _ at hx
    rw [e.apply_symm_apply,map_smul] at hx
    exact congrArg Subtype.val hx
  have ht : Equivariant L χ (g - c • f) := by
    intro k hk w
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hg k hk,hf k hk,LinearMap.sub_apply,
      LinearMap.smul_apply,map_sub,map_smul]
  have hx := vanish hv ht v.val v.prop (fun h ↦ hv'.2 (Subtype.ext h)) (sub_eq_zero.mpr he)
  exact ⟨c,fun w hw ↦ sub_eq_zero.mp (hx w hw)⟩

end BMSZ.Theory.SiegelOne
