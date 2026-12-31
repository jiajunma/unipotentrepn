import CombUnipotent.AC.LiftMultiplicity
import CombUnipotent.Howe.AlgebraicFull
import CombUnipotent.AC.Regular

/-! # Finite length and the bound for the full algebraic quotient -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

namespace Model

/-- No assumption on a target module, the orbit or the stable range. -/
theorem finite_on_realization (hs : ClassicalCover s) (ht : ClassicalCover t)
    (M : HC s X) (hl : M.FiniteLength) (T : HC t (Z.Full M)) (hr : Z.Realizes M T) :
    T.FiniteLength :=
  Z.length_of_compact hs.sheets ht M hl T hr (Z.finite_types hs M hl T hr)

/-- Howe's algebraic finite length assertion, on the actual full quotient. -/
theorem algebraic_length : AlgebraicLength Z :=
  Z.algebraic_length_of_compact fun hs _ _ _ _ _ M hl T hr ↦
    Z.finite_types hs M hl T hr

variable {xs ys : DualPart}

/-- The representation assertion of Lemma 8.5, for the given moment
inclusion. Scalar compatibility follows from the two substitutions. -/
theorem lemma_8_5_full (hdense : DenseWitness t)
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (hx : (shape P xs).Nonempty)
    (hi : P.momentRight Q ⁻¹' shapeClosure Q ys ⊆ P.momentLeft Q ⁻¹' shapeClosure P xs)
    (M : HC s X) (hl : M.FiniteLength) (hm : M.bounded ys) :
    ∃! T : HC t (Z.Full M), Z.Realizes M T ∧ T.FiniteLength ∧ T.bounded xs := by
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := V) (W := W) (ι := ι)
  let := moment_scalar (V := V) (ι := ι)
  obtain ⟨T,hr,hT⟩ := Z.algebraic_length hs ht hv X M hl
  refine ⟨T,⟨hr,hT,Z.bounded_of_realizes hdense hs ht hx hi M hl hm T hr hT⟩,?_⟩
  exact fun A hA ↦ (Z.realization ht hv X M).unique hA.1 hr

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

/-- The matching-sheet inequality. Only the target needs the witness. -/
theorem regular_bound (hdense : DenseWitness t) : RegularBound Z xs := by
  intro hs ht hv h hx X _ _ M hl hm
  have hy := descent_nonempty Z.chart.dual h hx
  constructor
  · exact (Z.lemma_8_5_full hdense hs ht hv hx (regular_inclusion Z.chart.dual h hx) M hl hm).exists
  intro hk F hF ha
  obtain ⟨m,hp⟩ := HC.power_of_bounded hF ha hm
  rw [slice_rank hy] at hp
  exact ⟨m,hp,Model.theorem_8_17 M hF ha Z (Z.polar h hx) hs.sheets hk hp⟩

end Model

end BMSZ.AC
