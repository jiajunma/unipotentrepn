import CombUnipotent.AC.NilpotentLift
import CombUnipotent.AC.NilpotentAdmissible

/-! # Algebraic compact tests on the full tensor quotient -/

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

open Analysis.SectionTen.HarishChandra

namespace Model

/-- The compact multiplicity required for descending chains, on any
realization of the specified actions. -/
theorem finite_types (hs : ClassicalCover s) (M : HC s X) (hl : M.FiniteLength)
    (N : HC t (Z.Full M)) (hr : Z.Realizes M N) :
    FiniteTypes N.K := by
  obtain ⟨F,hF,ha⟩ := M.exists_good hl
  obtain ⟨T,hT,he,_,hn⟩ := Z.nilpotent_transfer hs.sheets X M F hF ha
    (PowerTraces.nilpotent_symbols s hs X M hl F hF ha)
  have hk : (N.K : H → Module.End ℂ (Z.Full M)) = Z.K M := funext hr.1
  rw [← hk] at hT
  intro Y _ _ _ τ
  exact HC.finiteTypes_of_nil (M := N) hT (fun v ↦ (he v).trans (hr.2 _).symm) hn τ

/-- The unique realization with ascending chains and finite compact
multiplicities, with a good filtration on the same quotient. -/
theorem admissible_realization (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (M : HC s X) (hl : M.FiniteLength) :
    ∃! N : HC t (Z.Full M), Z.Realizes M N ∧
      WellFounded ((· > ·) : N.Parts → N.Parts → Prop) ∧ FiniteTypes N.K ∧
      ∃ T : Layers W (Z.Full M), Good T N.K ∧ (∀ v, T.act v = N.D (HC.direction P v)) ∧
        ∀ y ∈ Symbols.support P T.Gr, IsNilpotent y := by
  obtain ⟨N,⟨hr,hw,h⟩,_⟩ := Z.nilpotent_realization hs ht hv M hl
  obtain ⟨F,hF,ha⟩ := M.exists_good hl
  obtain ⟨T,hT,he,_,hn⟩ := h F hF ha
  refine ⟨N,⟨hr,hw,Z.finite_types hs M hl N hr,T,hT,he,hn⟩,?_⟩
  intro A hA
  exact (Z.realization ht hv X M).unique hA.1 hr

end Model

end BMSZ.AC
