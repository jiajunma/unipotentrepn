import CombUnipotent.Theory.SiegelTypesSeparate

/-! # A character in a reciprocal-series socle lifts to a smaller oscillator -/

noncomputable section

namespace BMSZ.Theory.SiegelTypes
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual
variable (P : SiegelProblem) (Z : P.family.Residue (Lower P.xs))
  {L : Sections P.R} (B : Dual P.factors L) {r : Lower P.xs}
  {N : Submodule ℂ L.X} (hN : Socle L N) (hr : Includes L N (lower Z r))

include hN hr in
theorem lower_le (h : Simple Z) (hC : ClosedLower Z L) (e : Image P.factors Z B r) :
    N ≤ e.map.range := by
  obtain ⟨x,hx,hx',hi⟩ := hr
  obtain ⟨y,hy,hy',hj⟩ := e.includes
  have he : x = _ := line B hj hi hy'
  have hx'' : x ∈ e.map.range := he.symm ▸ e.map.range.smul_mem _ hy
  have hs := e.socle h hC
  rcases hN.2.2 (N ⊓ e.map.range) (hN.1.inter hs.1)
      (fun g v hv ↦ ⟨hN.2.1 g v hv.1,hs.2.1 g v hv.2⟩) inf_le_left with h₀|h₁
  · have : x ∈ N ⊓ e.map.range := ⟨hx,hx''⟩
    rw [h₀,Submodule.mem_bot] at this
    exact (hx' this).elim
  exact inf_eq_left.mp h₁

include hN hr B in
theorem smaller_lift (hc : P.s = .Cstar) (h : Simple Z) (hC : ClosedLower Z L)
    {ω : P.R.native.K →* ℂ} (ho : Continuous ω) (hx : Includes L N ω) :
    ∃ v : Model (Z.n r), v ≠ 0 ∧
      (∀ u : (Z.H r).native.K, Symplectic.source (Z.d r).ambient u.val v = v) ∧
      ∀ a : P.R.native.K, (Symplectic.target (Z.d r).ambient).act a.val v = ω a • v := by
  obtain ⟨e⟩ := image P.factors Z B r (SiegelBoundary.lower P hc Z)
  obtain ⟨x,hx,hx',he⟩ := hx
  obtain ⟨z,hz⟩ := lower_le P Z B hN hr h hC e hx
  change e.map z = x at hz
  have hn : z ≠ 0 := fun h ↦ hx' (hz.symm.trans (by rw [h,map_zero]))
  have ht (a : P.R.native.K) : row Z r a.val z = ω a • z := by
    apply e.injective h
    rw [e.equivariant,map_smul,hz,he]
  obtain ⟨v,hv,hs,ha⟩ := lift (Z.d r) (UnitaryCharacter.trivial _) ω ho hn
    (fun a ↦ (one_smul ℂ _).trans (ht a))
  refine ⟨v,hv,hs,fun a ↦ ?_⟩
  exact (one_smul ℂ _).symm.trans (ha a)

end BMSZ.Theory.SiegelTypes
