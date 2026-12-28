import CombUnipotent.Theory.SiegelGeneratorPoint

/-! # From a real directional derivative to all complex commutators -/

noncomputable section

namespace BMSZ.Theory.SiegelGenerator
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} {S : ScalarSection u ψ L}
  {Q : Form ι b} {n : ℕ}

namespace Chart
variable (G : Chart S Q n)

/-- Real noncompact directions with their actual weak derivatives.
Only the compact-coordinate derivative is specified. -/
def Derivatives : Prop :=
  ∀ B, Q.sharp B = Bᴴ → ∀ v, ∃ (p : ℝ → R.G) (w : L.X), p 0 = 1 ∧ Continuous p ∧
    (∀ f : L.X →L[ℂ] ℂ, HasDerivAt (fun t ↦ f (L.τ (p t) v)) (f w) 0) ∧
    ∀ a, HasDerivAt (fun t ↦ S.compact (L.τ (p t) v) a) (G.velocity B v a) 0

theorem real_first (h : G.Derivatives) (B) (hb : Q.sharp B = Bᴴ) (V : Submodule ℂ L.X)
    (v) (hv : v ∈ V) : G.bracket B v ∈ SiegelBarrier.first L V := by
  obtain ⟨p,w,hp,hc,hw,he⟩ := h B hb v
  have hm : w ∈ SiegelBarrier.first L V := Submodule.subset_span ⟨v,hv,p,hp,hc,hw⟩
  have ht : G.bracket B v = (2:ℂ) • w := by
    apply S.inj
    ext1 a
    rw [G.formula,map_smul,smul_apply,smul_eq_mul]
    exact congrArg ((2:ℂ) * ·)
      ((he a).unique (hw ((ContinuousMap.evalCLM ℂ a).comp S.compact)))
  rw [ht]
  exact Submodule.smul_mem _ _ hm

theorem first (h : G.Derivatives) (B) (V : Submodule ℂ L.X)
    (v) (hv : v ∈ V) : G.bracket B v ∈ SiegelBarrier.first L V := by
  obtain ⟨X,Y,hx,hy,he,_⟩ := Q.decompose G.orthonormal B
  rw [he,G.add,LinearMap.add_apply,LinearMap.smul_apply]
  exact Submodule.add_mem _ (G.real_first h X hx V v hv)
    (Submodule.smul_mem _ _ (G.real_first h Y hy V v hv))

end Chart

end BMSZ.Theory.SiegelGenerator
