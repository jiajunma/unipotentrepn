import CombUnipotent.Theory.SiegelScopeCover

/-! # Metaplectic connectedness over a connected real symplectic group -/

noncomputable section

namespace BMSZ.Theory.SiegelScope
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual

open SiegelLength NativeMiddle
variable {R : ClassicalGroup} (c : R.CoverData)

variable [PreconnectedSpace R.H]

private theorem saturated (s : Set R.G) (hs : IsClopen s)
    (hmem : ∀ x y : R.G, rep R x = rep R y → x ∈ s → y ∈ s) :
    s = ∅ ∨ s = Set.univ := by
  have hp : R.native.cover.proj ⁻¹' (R.native.cover.proj '' s) = s := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact hmem y x (congrArg R.matrix.rep he) hy
    exact fun hx ↦ ⟨x,hx,rfl⟩
  have hq := R.native.cover.openMap.isQuotientMap R.native.cover.cont R.native.cover.onto
  have hc : IsClopen (R.native.cover.proj '' s) := hq.isClopen_preimage.mp (by rwa [hp])
  rcases isClopen_iff.mp hc with he|he
  · left
    rw [← hp,he,Set.preimage_empty]
  right
  rw [← hp,he,Set.preimage_univ]

include c

theorem clopen_square (s : Set R.G) (hs : IsClopen s) (x : R.G) (hx : x ∈ s) (g : R.G) :
    x * (g*g) ∈ s := by
  let V := (fun y : R.G ↦ x * (y*y)) ⁻¹' s
  have hc : IsClopen V := hs.preimage (continuous_const.mul (continuous_id.mul continuous_id))
  have hu := saturated V hc (fun a b he ha ↦ by
    change x * (b*b) ∈ s
    rw [← RadicalCover.square_eq (small c) he]
    exact ha)
  have h1 : (1 : R.G) ∈ V := by simpa [V] using hx
  change g ∈ V
  rw [hu.resolve_left (Set.ne_empty_iff_nonempty.mpr ⟨1,h1⟩)]
  exact Set.mem_univ _

theorem connected (h : R.sig.kind = .M) (hn : 0 < R.sig.p) : ConnectedSpace R.G := by
  obtain ⟨k,_,he,hm⟩ := obstruction c h hn
  obtain ⟨v,hv⟩ : ∃ g, rep R g = k := R.onto k
  have hd : rep R (v*v) = 1 := by rw [map_mul,hv,he]
  obtain ⟨z,hz⟩ := small c
  have hvz := (hz _ hd).resolve_left (hm _ hv)
  refine connectedSpace_iff_clopen.mpr ⟨⟨1⟩,fun s hs ↦ saturated s hs ?_⟩
  intro x y heq hx
  have hk : rep R (x⁻¹*y) = 1 := by rw [map_mul,map_inv,heq,inv_mul_cancel]
  rcases hz _ hk with h1|h2
  · rwa [← inv_mul_eq_one.mp h1]
  have hxv := clopen_square c s hs x hx v
  rwa [hvz,← h2,mul_inv_cancel_left] at hxv

end BMSZ.Theory.SiegelScope
