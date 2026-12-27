import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionLabels

/-! # Recovering both cycle readings from support and open multiplicities -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- The geometric support assertion and the Schmid--Vilonen comparison
at each open orbit separately. -/
def comparison (d : A.CoverData) (xs : DualPart) (π : A.G →* (X →L[ℂ] X)) (v : SYD.Cycle) :=
  ∃ F : Layers A.V X, Layers.Good (A.native.paths d.finite) A.native.K.subtype π F ∧
    Module.support (Poly A.V) F.Gr ⊆ PrimeSpectrum.zeroLocus (output A.space xs : Set (Poly A.V)) ∧
    ∀ j ∈ (orbitRanks A.space xs).points,
      v j = multiplicity (orbitRanks A.space xs) F.Gr j

variable {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}

theorem comparison.ranked {d : A.CoverData} {v : SYD.Cycle}
    (h : comparison d xs π v) (hv : v.support ⊆ (orbitRanks A.space xs).points) :
    ranked d xs π v := by
  obtain ⟨F,f,hs,hm⟩ := h
  have := Polarized.graded_noetherian f
  exact ⟨F,f,reads_of_support _ hv hs hm⟩

variable {i k : Cases s xs} (Z : Diagrams A U R s xs q i) (u : Z.family.Coordinates k)

/-- In the representation-theoretic inputs, Barbasch's theorem is used
only at the real source cycle and the coefficient comparison is used
only for the open orbits in the two actual tables. -/
def RealCycles.of_comparison (m : real_source u) (n : real_target u)
    (h : comparison (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))
      π (RealClasses.encode m))
    (h' : comparison (Z.phase i).target (doubledOrbit s xs (q.1+q.2))
      ρ (RealClasses.encode n))
    (hi : ∃ a, at_support u m a ∧ n = ∑ z ∈ m.support, m z • a z) :
    RealCycles Z u π ρ where
  source := m
  target := n
  source_sv := h.ranked (source_table u m)
  target_sv := h'.ranked (target_table u n)
  induced := hi

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
