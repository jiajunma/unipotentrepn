import CombUnipotent.Analysis.SymplecticGeneral
import CombUnipotent.Analysis.PositiveRealFull

/-! # Equivariant projections from full to integral lifts -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {l : ℕ} {G H : Type*} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {π : H →* (E →L[ℂ] E)} {J : Pairing E V}
  (A : Oscillator (G × H) l)

theorem commutes (g : G) (h : H) (u : Model l) :
    (target A).act g (source A h u) = source A h ((target A).act g u) := by
  change (A.atPoint (g,1)).op ((A.atPoint (1,h)).op u) =
    (A.atPoint (1,h)).op ((A.atPoint (g,1)).op u)
  rw [← A.mul,← A.mul]; simp

def full (π : H →* (E →L[ℂ] E)) :=
  (target A).onFull π (source A) (commutes A)

variable [MeasurableSpace H] {dh : Measure H}
  {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))}
  {b : ℝ} {Φ : H → Pairing E V}
  (I : MatrixIntegral dh Φ (fun h ↦ A.coeff (1,h)) p q b)

/-- The projection is fixed on every representative and is equivariant. -/
def Projects (π : H →* (E →L[ℂ] E)) : Prop :=
  ∃ f : (CompletedTensor E (Model l) ⧸ differences A π) →L[ℂ]
      (CompletedTensor E (Model l) ⧸ I.form.ker),
    IsQuotientMap f ∧ IsOpenMap f ∧
    (∀ x, f ((differences A π).mkQ x) = I.form.ker.mkQ x) ∧
    ∀ g z, f (full A π g z) = (target A).onQuotient I g (f z)

variable [MeasurableMul H] [dh.IsMulRightInvariant]

theorem project (h : ∀ g k x u, Φ g (π k x) u = Φ (g*k) x u) : Projects A I π := by
  refine (target A).projection π (source A) (commutes A) I h ?_
  intro g k y v
  change (A.atPoint (1,g)).coeff ((A.atPoint (1,k)).op y) v = (A.atPoint (1,g*k)).coeff y v
  rw [Implementer.coeff_apply,Implementer.coeff_apply,← A.mul]
  simp

theorem project_input
    (L : MatrixIntegral dh (coefficients π J) (fun g ↦ A.coeff (1,g)) p q b) :
    Projects A L π := by
  apply project
  intro g k x u
  change J (π g (π k x)) u = J (π (g*k) x) u
  rw [map_mul]
  rfl

end BMSZ.Analysis.Symplectic
