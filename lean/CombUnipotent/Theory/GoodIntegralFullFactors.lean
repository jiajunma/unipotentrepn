import CombUnipotent.Theory.GoodIntegralFullImage
import CombUnipotent.Theory.GoodIntegralFullAmbient

/-! # Restriction of the quotient map to one Rallis summand -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.FullBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open ClassicalGroup StarExact StarExact.IntegralTests CompletedTensor Symplectic.Two
open Heisenberg.TensorIdentification
attribute [local instance] StarExact.full_smul
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  (F : ClassicalGroup.Family A U R s xs q)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {π : A.G →* (X →L[ℂ] X)} {L : Sections R} {Y : Sections U}

omit [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X] in
theorem balance (c : ℂ) (x : X) (z : L.X) :
    pureTensor (c • x) z = pureTensor x (c • z) := by
  change CompletedTensor.pure (c • x) z = CompletedTensor.pure x (c • z)
  rw [map_smul,map_smul]
  rfl

theorem split (h : Setup s xs q) (k : Cases s xs) :
    ∃ B, Splits B (F.d k).ambient (F.d k).first (F.d k).second F.j F.ι := by
  have hv : (0 : MarkedCycle) ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q :=
    Submodule.zero_mem _
  have hm : -(kappa s xs.sum (q.1+q.2) : ℝ) - 1 < 0 := by
    have h₀ : (0 : ℝ) ≤ kappa s xs.sum (q.1+q.2) := Nat.cast_nonneg _
    linarith
  have hs := ((F.d k).normalization (F.phase k)).tensor
    (Two.Margins.of_split (F.split h hv k) hm)
  rwa [F.left k,F.right k] at hs

variable (p : CompletedTensor X L.X →L[ℂ] Y.X)
  (h : ∀ g x z, p (pureTensor (π g x) (L.τ (F.j g) z)) = p (pureTensor x z))
  (ht : ∀ k x z, p (pureTensor x (L.τ (F.ι k) z)) = Y.τ k (p (pureTensor x z)))

abbrev summand (π : A.G →* (X →L[ℂ] X)) (k : Cases s xs) :=
  space (F.d k) ((F.γ k).twist π)

include h ht in
theorem factor (hs : Setup s xs q) (k : Cases s xs) (i : F.space k →L[ℂ] L.X)
    (hi : ∀ g z, i (F.action k g z) = L.τ g (i z)) :
    ∃ Q : summand F π k →L[ℂ] Y.X,
      (∀ z, ∃ w, Q w = p (CompletedTensor.map (ContinuousLinearMap.id ℂ X) i z)) ∧
      ∀ y w, Q (terminal F π k y w) = Y.τ y (Q w) := by
  let r := p.comp (CompletedTensor.map (ContinuousLinearMap.id ℂ X) i)
  have er (x z) : r (pureTensor x z) = p (pureTensor x (i z)) := by
    unfold r
    rw [ContinuousLinearMap.comp_apply,CompletedTensor.map_pure]
    rfl
  refine on_ambient (F.d k) ((F.γ k).twist π) ((F.χ k).val.comp F.ι) Y.τ
    (split F hs k) r ?_ ?_
  · intro g x z
    rw [er,er]
    change p (pureTensor ((F.γ k).val g • π g x) _) = _
    rw [balance (L := L),← map_smul i,F.twist]
    exact (congrArg (fun t ↦ p (pureTensor (π g x) t)) (hi (F.j g) z)).trans (h g x (i z))
  intro y x z
  rw [er,er,← map_smul p]
  change p ((F.χ k).val (F.ι y) • CompletedTensor.pure x _) = _
  rw [← map_smul (CompletedTensor.pure x),← map_smul i]
  exact (congrArg (fun t ↦ p (pureTensor x t)) (hi (F.ι y) z)).trans (ht y x (i z))

end BMSZ.Theory.GoodIntegral.FullBound
