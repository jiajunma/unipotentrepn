import CombUnipotent.AC.NilpotentTransfer
import CombUnipotent.AC.TraceSupport
import CombUnipotent.Howe.PolynomialAction

/-! # The exact filtration and nilpotence on the unique algebraic realization -/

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

/-- For each specified filtration, choose the actual image filtration.
The nilpotence assertion is a propagation property of the same symbol map. -/
theorem filtered_lift [SMulCommClass (Poly V) (Poly W) (Pol ι)]
    (M : HC s X) (hs : Sheet s) {F : Layers V X}
    (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u)) :
    ∃ T : Layers W (Z.Full M), ∃ hT : Good T (Z.K M),
      (∀ v, T.act v = Z.D M (HC.direction P v)) ∧ T.space = level F (Z.q M) ∧
      (∃ f : Theta (Poly V) (Poly W) a hF.graded →ₗ[Poly W] T.Gr, Function.Surjective f ∧
        ∀ g z, f (b.action hF.graded g z) = hT.graded g (f z)) ∧
      ((∀ y ∈ Symbols.support Q F.Gr, IsNilpotent y) →
        ∀ y ∈ Symbols.support P T.Gr, IsNilpotent y) := by
  letI := moment_tower (of_pullback α β Z.src)
  letI := moment_tower (of_pullback β α Z.tgt)
  letI := moment_scalar (V := V) (ι := ι)
  obtain ⟨hT,hf,he,_⟩ := Z.lift_good M hs hF ha
  refine ⟨_,hT,fun _ ↦ rfl,rfl,⟨_,hf,he⟩,fun hn ↦ ?_⟩
  obtain ⟨n,hm⟩ := Symbols.power_of_nil (Symbols.on_slice ha) hn
  obtain ⟨l,hl⟩ := Z.transport_nil
  exact Symbols.nil_of_power (Image.bounded _ hl (ThetaQuotient.of_map hf).onto hm)

/-- Issue 236 with only the sheet condition on the source. -/
theorem nilpotent_transfer : Z.NilpotentTransfer := by
  intro hs X _ _ M F hF ha hn
  letI := moment_comm (V := V) (W := W) (ι := ι)
  obtain ⟨T,hT,he,hs,_,hp⟩ := Z.filtered_lift M hs hF ha
  exact ⟨T,hT,he,hs,hp hn⟩

/-- No target length is assumed in the construction. The target module
is chosen once, before quantification over all source filtrations. -/
theorem realized_filtrations (hn : HC.NilpotentSymbols s)
    (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (M : HC s X) (hl : M.FiniteLength) :
    ∃! N : HC t (Z.Full M), Z.Realizes M N ∧
      WellFounded ((· > ·) : N.Parts → N.Parts → Prop) ∧
      ∀ (F : Layers V X), Good F M.K → (∀ u, F.act u = M.D (HC.direction Q u)) →
        ∃ T : Layers W (Z.Full M), Good T N.K ∧ (∀ v, T.act v = N.D (HC.direction P v)) ∧
          T.space = level F (Z.q M) ∧ ∀ y ∈ Symbols.support P T.Gr, IsNilpotent y := by
  obtain ⟨N,hr,hu⟩ := Z.realization ht hv X M
  refine ⟨N,⟨hr,Z.ascending hs.sheets X M hl N hr,?_⟩,fun _ h ↦ hu _ h.1⟩
  intro F hF ha
  obtain ⟨T,hT,he,hL,hp⟩ := Z.nilpotent_transfer hs.sheets X M F hF ha (hn hs X M hl F hF ha)
  have hk : (fun g ↦ N.K g) = Z.K M := funext hr.1
  rw [← hk] at hT
  exact ⟨T,hT,fun v ↦ (he v).trans (hr.2 _).symm,hL,hp⟩

end Model

end BMSZ.AC
