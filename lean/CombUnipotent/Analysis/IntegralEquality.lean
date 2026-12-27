import CombUnipotent.Analysis.IntegralSplit
import CombUnipotent.Analysis.PositiveRealFull

/-!
# The comparison in (10.2) and equality for all three lifts

Cycle additivity on equivariant quotients, the geometric upper bound
of Theorem 8.17, and the weak cycle of the induced representation are
representation-theoretic inputs. The quotient used for the first
comparison is the open equivariant map from the Haar pairing.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

variable {s : Kind} {xs : DualPart} {p q : Signs} {v w x : MarkedCycle}
open MeasureTheory Topology BMSZ.Analysis.Positive

/-- The integral, full smooth, and algebraic cycle in increasing order. -/
structure Comparison (a b c d : MarkedCycle) : Prop where
  effective : 0 ≤ a
  quotient : a ≤ b
  smooth : b ≤ c
  geometric : c ≤ d

theorem Comparison.le {a b c d : MarkedCycle} (h : Comparison a b c d) : a ≤ d :=
  h.quotient.trans (h.smooth.trans h.geometric)

theorem Comparison.exact {a b c d : MarkedCycle} (h : Comparison a b c d) (he : a = d) :
    a = d ∧ b = d ∧ c = d :=
  ⟨he,le_antisymm (h.smooth.trans h.geometric) (he ▸ h.quotient),
    le_antisymm h.geometric (he ▸ h.quotient.trans h.smooth)⟩

section Projection
variable {H G : Type*} [Group H] [Group G] [MeasurableSpace G] [MeasurableMul G]
  {dg : Measure G} [dg.IsMulRightInvariant]
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  {P : Seminorm ℂ (CompletedTensor E F)} {Q : Seminorm ℂ (CompletedTensor U V)}
  {C : ℝ}

/-- Only ordinary convergence is used to construct the comparison map. -/
theorem projection_step (T : Target H B) (ρ : G → E →L[ℂ] E) (σ : G → F →L[ℂ] F)
    (hcomm : ∀ h g y, T.act h (σ g y) = σ g (T.act h y))
    (I : MatrixIntegral dg A B P Q C)
    (hρ : ∀ g k x u, A g (ρ k x) u = A (g * k) x u)
    (hσ : ∀ g k y v, B g (σ k y) v = B (g * k) y v)
    {a b c d : MarkedCycle}
    (ha : 0 ≤ a) (halg : b ≤ c) (hgeo : c ≤ d)
    (hadd : ∀ f : (CompletedTensor E F ⧸ Target.rel ρ σ) →L[ℂ]
        (CompletedTensor E F ⧸ I.form.ker), IsOpenMap f → Function.Surjective f →
      (∀ h z, f (T.onFull ρ σ hcomm h z) = T.onQuotient I h (f z)) →
        ∃ k : MarkedCycle, 0 ≤ k ∧ b = a + k) :
    Comparison a b c d := by
  obtain ⟨f,hf,ho,_,he⟩ := T.projection ρ σ hcomm I hρ hσ
  obtain ⟨k,hk,rfl⟩ := hadd f ho hf.surjective he
  exact ⟨ha,le_add_of_nonneg_right hk,halg,hgeo⟩

end Projection

/-- Cycles of the three representations considered in (10.2). -/
structure Three where
  integral : MarkedCycle
  full : MarkedCycle
  alg : MarkedCycle

def Three.bounded (a : Three) (d : MarkedCycle) := Comparison a.integral a.full a.alg d

def Three.agree (a : Three) (d : MarkedCycle) :=
  a.integral = d ∧ a.full = d ∧ a.alg = d

/-- All geometric comparisons in §10.2 are only needed in the ordinary
range. They include the twists required for C and M. -/
theorem theorem_10_2 (h : Setup s xs q) {μ : ℝ}
    (hμ : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < μ)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a b : Signs × Bool → Three)
    (h₁ : ∀ i ∈ tests s xs.sum, 0 < μ + (xs.sum : ℝ) - s.dual.nu (q.1+q.2 : ℕ) →
      (a i).bounded (formula s xs q i.1 (source v i.2)))
    (h₂ : ∀ i ∈ tests s xs.sum,
      s.nu xs.sum - ((finalSig s xs q).1+(finalSig s xs q).2 : ℕ) <
        ((q.1+q.2 : ℕ) : ℝ) - s.nu xs.sum -
          loss s.delta (μ + xs.sum - s.dual.nu (q.1+q.2 : ℕ)) →
      (b i).bounded (secondMap s xs q i.1 (a i).integral))
    (ht : (∑ i ∈ tests s xs.sum, forget (b i).integral) =
      doubleFactor s • inductionMap s.dual (kappa s xs.sum (q.1+q.2)) (forget v)) :
    ∀ i ∈ tests s xs.sum,
      (a i).agree (formula s xs q i.1 (source v i.2)) ∧
      (b i).agree (secondMap s xs q i.1 (a i).integral) := by
  have ha (i) (hi : i ∈ tests s xs.sum) := test_data h.part h.star_even hv hi
  have hd (i) (hi : i ∈ tests s xs.sum) := h.convergence hμ (ha i hi).1 (ha i hi).2.1
  have hc (i) (hi : i ∈ tests s xs.sum) :
      Bounds s xs q i.1 (source v i.2) (a i).integral (b i).integral :=
    ⟨(h₁ i hi (hd i hi).1).effective, (h₁ i hi (hd i hi).1).le,
      (h₂ i hi (hd i hi).2.2.2).le⟩
  intro i hi
  obtain ⟨e₁,e₂⟩ := equality h.good h.part h.size h.row h.star_even hv
    (fun i ↦ (a i).integral) (fun i ↦ (b i).integral) hc ht i hi
  exact ⟨Comparison.exact (h₁ i hi (hd i hi).1) e₁,Comparison.exact (h₂ i hi (hd i hi).2.2.2) e₂⟩

end BMSZ.Analysis.SectionTen
