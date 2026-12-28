import CombUnipotent.Theory.SiegelGraphMotion

/-! # The first derivative of a section depends on the graph tangent -/

noncomputable section

namespace BMSZ.Theory.SiegelGraph
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator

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

open SiegelLength

open Filter Topology

def matrix (T : Matrix ι ι ℂ) : ι → ι → ℂ := fun i j ↦ T i j

/-- Smoothness on the compact graph manifold, used only to first order.
No regularity is required of a choice of compact representative. -/
def Regular (G : Chart S Q n) : Prop :=
  ∀ a v, ∃ f : (ι → ι → ℂ) → ℂ, DifferentiableAt ℝ f (matrix (G.Z a)) ∧
    ∀ᶠ z in 𝓝 (matrix (G.Z a)), ∀ c, matrix (G.Z c) = z → S.compact v c = f z

variable {G : Chart S Q n}

theorem Regular.restrict (h : Regular G) (a : R.native.K) (v : L.X) :
    ∃ l : (ι → ι → ℂ) →L[ℝ] ℂ, ∀ (p : ℝ → R.native.K) (X : Matrix ι ι ℂ),
      G.Z (p 0) = G.Z a → Tangent (G.Z ∘ p) X →
        HasDerivAt (fun t ↦ S.compact v (p t)) (l (matrix X)) 0 := by
  obtain ⟨f,hf,he⟩ := h a v
  refine ⟨fderiv ℝ f (matrix (G.Z a)),fun p X hp hx ↦ ?_⟩
  have hm : HasDerivAt (fun t ↦ matrix (G.Z (p t))) (matrix X) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ hx i j
  rw [← hp] at hf he ⊢
  apply (hf.hasFDerivAt.comp_hasDerivAt 0 hm).congr_of_eventuallyEq
  filter_upwards [hm.continuousAt.eventually he] with t ht
  exact ht (p t) rfl

theorem Regular.derivative (h : Regular G) (a : R.native.K) (v : L.X)
    {X : Matrix ι ι ℂ} (hx : Q.sharp X = Xᴴ) (hs : Q.sharp X = -X)
    {p : ℝ → R.native.K} (hp : G.Z (p 0) = G.Z a)
    (hd : Tangent (G.Z ∘ p) (G.Z a * X)) :
    HasDerivAt (fun t ↦ S.compact v (p t)) (S.compact (G.D X v) a) 0 := by
  obtain ⟨k,hk,h₁,h₂⟩ := G.tangent X hx hs
  obtain ⟨l,hl⟩ := h.restrict a v
  have hw := hl (fun t ↦ a * k t) _ (by rw [hk,mul_one]) (h₁ a)
  rw [← hw.unique (h₂ a v)]
  exact hl p _ hp hd

theorem Regular.value (h : Regular G) (a c : R.native.K) (he : G.Z c = G.Z a) (v : L.X) :
    S.compact v c = S.compact v a := by
  obtain ⟨f,_,hf⟩ := h a v
  exact (hf.self_of_nhds c (congrArg matrix he)).trans (hf.self_of_nhds a rfl).symm

end BMSZ.Theory.SiegelGraph
