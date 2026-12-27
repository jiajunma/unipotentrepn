import CombUnipotent.Analysis.SharpFactor

/-! # Joint compact phase and positivity of the two polar factors -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open Symplectic Two Heisenberg ClassicalSpace
open scoped InnerProductSpace ComplexConjugate

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {S T : Signature} {t : G → Coord S.rank} {r : H → Coord T.rank}
  {X : Defining S t} {Y : Defining T r} {l : ℕ} {B : Oscillator (G × H) l}
  {a : CompactLine X} {b : CompactLine Y}
  (P : DualPair X Y B) (h : Normalized B a b)

include h in
theorem rotates {u : G} {v : H} (hu : u ∈ Kernel.compact X.data.rep)
    (hv : v ∈ Kernel.compact Y.data.rep) : Rotates B (u,v) := by
  rw [Rotates,h.value hu hv]
  exact h u hu v hv

variable {x : G} {y : H}

include P h in
theorem positive_square (hx : AxisFactor X x) (hy : AxisFactor Y y) :
    ∃ s : ℝ, 0 < s ∧ B.vacuum (x*x,y*y) = s := by
  obtain ⟨hx,⟨d⟩,u,hu,hu'⟩ := hx
  obtain ⟨hy,⟨e⟩,v,hv,hv'⟩ := hy
  have hc : Rotates B (u,v)⁻¹ :=
    rotates h ((Kernel.compact _).inv_mem hu) ((Kernel.compact _).inv_mem hv)
  have hr : star (B.vacuum (x,y)) = B.vacuum (x,y) := by
    rw [vacuum_inverse,← show (u,v) * (x,y) * (u,v)⁻¹ = (x,y)⁻¹ from Prod.ext hu' hv',
      hc.conjugate]
  rw [Oscillator.vacuum_eq] at hr
  rw [Oscillator.vacuum_eq,show (x*x,y*y) = (x,y)*(x,y) from rfl, B.mul]
  exact Axis.of_polar _ (polar_pair P.basis d e hx hy) (P.implements (x,y)) hr

include P h in
theorem phase {u : G} {v : H}
    (hu : u ∈ Kernel.compact X.data.rep) (hv : v ∈ Kernel.compact Y.data.rep)
    (hx : AxisFactor X x) (hy : AxisFactor Y y) :
    B.vacuum (u*(x*x),v*(y*y)) =
      zeta a b u v * ‖B.vacuum (u*(x*x),v*(y*y))‖ := by
  obtain ⟨s,hs,he⟩ := positive_square P h hx hy
  have h₀ := (rotates h hu hv).norm
  have hc : Rotates B (u,v)⁻¹ :=
    rotates h ((Kernel.compact _).inv_mem hu) ((Kernel.compact _).inv_mem hv)
  rw [show (u*(x*x),v*(y*y)) = (u,v)*(x*x,y*y) from rfl,hc.left,he,
    norm_mul,h₀,one_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,h.value hu hv]

end BMSZ.Analysis.Sharp
