import CombUnipotent.AC.CentralCone
import CombUnipotent.AC.FilteredLift
import CombUnipotent.AC.Independence

/-! # Nilpotent support on all good filtrations of the fixed full quotient -/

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

/-- First choose the unique realization, then lift each individual
source filtration on this same quotient with the specified weights. -/
theorem nilpotent_realization
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (M : HC s X) (hl : M.FiniteLength) :
    ∃! N : HC t (Z.Full M), Z.Realizes M N ∧
      WellFounded ((· > ·) : N.Parts → N.Parts → Prop) ∧
      ∀ (F : Layers V X), Good F M.K → (∀ u, F.act u = M.D (HC.direction Q u)) →
        ∃ T : Layers W (Z.Full M), Good T N.K ∧ (∀ v, T.act v = N.D (HC.direction P v)) ∧
          T.space = level F (Z.q M) ∧ ∀ y ∈ Symbols.support P T.Gr, IsNilpotent y :=
  Z.realized_filtrations (PowerTraces.nilpotent_symbols s) hs ht hv M hl

/-- Changing the filtration preserves the support condition without any
assumption on descending chains or the vacuum square of the target. -/
theorem nilpotent_on_realization (hs : ClassicalCover s)
    (M : HC s X) (hl : M.FiniteLength) (N : HC t (Z.Full M)) (hr : Z.Realizes M N)
    {U : Layers W (Z.Full M)} (hU : Good U N.K)
    (hb : ∀ v, U.act v = N.D (HC.direction P v)) :
    ∀ y ∈ Symbols.support P U.Gr, IsNilpotent y := by
  obtain ⟨F,hF,ha⟩ := M.exists_good hl
  have hn := PowerTraces.nilpotent_symbols s hs X M hl F hF ha
  obtain ⟨T,hT,he,_,hp⟩ := Z.nilpotent_transfer hs.sheets X M F hF ha hn
  have hk : (N.K : H → Module.End ℂ (Z.Full M)) = Z.K M := funext hr.1
  rw [← hk] at hT
  have htu : T.act = U.act := funext fun v ↦ (he v).trans ((hr.2 _).symm.trans (hb v).symm)
  obtain ⟨m,hm⟩ := Symbols.power_of_nil (Symbols.on_slice (M := N) fun v ↦
    (he v).trans (hr.2 _).symm) hp
  obtain ⟨l,hq⟩ := Good.transfer_power htu hT hU hm
  exact Symbols.nil_of_power hq

end Model

end BMSZ.AC
