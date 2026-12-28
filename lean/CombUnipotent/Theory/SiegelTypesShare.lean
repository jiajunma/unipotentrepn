import CombUnipotent.Theory.SiegelTypesProduct

/-! # A simple constituent containing the line is contained in the corresponding image -/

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
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors)
open SiegelSeed Diagonal.Forms

variable {M : Submodule ℂ (Space P)} {i : Cases s xs}
  (hM : Stable P M) (hm : Minimal P M)

include hM hm in
theorem contained (h : Occurs P M i) (hC : Closed P) (e : Copy P i) : M ≤ e.map.range := by
  obtain ⟨x,hx,hx',hi⟩ := h
  obtain ⟨y,hy,hy',hj⟩ := e.occurs
  obtain ⟨c,hc⟩ := multiple P hj hi hy'
  have hx'' : x ∈ e.map.range := hc.symm ▸ e.map.range.smul_mem c hy
  have hs := e.stable hC
  have ht : Stable P (M ⊓ e.map.range) :=
    ⟨hM.1.inter hs.1,fun g v hv ↦ ⟨hM.2 g v hv.1,hs.2 g v hv.2⟩⟩
  rcases hm _ ht inf_le_left with h₀|h₁
  · have : x ∈ M ⊓ e.map.range := ⟨hx,hx''⟩
    rw [h₀,Submodule.mem_bot] at this
    exact (hx' this).elim
  exact inf_eq_left.mp h₁

end BMSZ.Theory.SiegelTypes
