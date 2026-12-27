import CombUnipotent.Analysis.PositivePullFamily

/-! # Positivity on the original group from intrinsically constructed auxiliary actions -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open RootDensity MeasureTheory MeasureTheory.Measure Heisenberg ActualExtension

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]
  {V₀ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [FiniteDimensional ℂ V₀]
  {A : ClassicalSpace V₀} {M : A.MatrixModel H} {a s x y : Signature} {μ : ℝ}
  [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (dg : Measure G) [dg.IsHaarMeasure]
  (D : Extension G M a)
  {G' : Type*} [Group G'] [TopologicalSpace G']
  {b c l : ℕ}
  {E U : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {π : G →* (E →L[ℂ] E)} {J : Pairing E U} {f : E →L⋆[ℂ] U}
  (F : UnitaryForm (fun g ↦ π g) (realize J f)) (hπ : ∀ x, Continuous fun g ↦ π g x)

  {O : Oscillator (G' × G) l}
  (L : Control a s μ)
  {p : Seminorm ℂ E} {q : Seminorm ℂ U}
  (hA : CoeffBound (Symplectic.coefficients π J) p q (L.U ∘ D.coord))
  {P₀ : Seminorm ℂ (CompletedTensor E (Analysis.Model l))}
  {Q₀ : Seminorm ℂ (CompletedTensor U (Analysis.Model l))}
  {d₀ : ℝ}
  (I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g)) P₀ Q₀ d₀)
  {v : G' → Coord s.rank} {Z : Symplectic.Defining s v}
  (T : Symplectic.DualPair Z D.defining O)
  (hZ : Z.space.gradingSignature = (s.p,s.q))

include F hπ hA T hZ in
theorem positive :
    ∀ z, Nonnegative (realize I.form (CompletedTensor.conjMap f TensorIdentification.conjugation) z z) := by
  have := D.localG
  obtain ⟨x,y,P⟩ := pieces L.dual L.size
  obtain ⟨m,i,j,X,Y,B,C,⟨V⟩,⟨W⟩,hX,hY⟩ := D.auxiliary P
  let ρ := m.cover
  let D₀ := D.above ρ
  obtain ⟨dγ,hγ,hp⟩ := ρ.liftHaar dg
  let π₀ := π.comp ρ.proj
  let O₀ := O.pull ((MonoidHom.fst G' m.Total).prod (ρ.proj.comp (MonoidHom.snd G' m.Total)))
    (continuous_fst.prodMk (ρ.cont.comp continuous_snd))
  have F₀ : UnitaryForm (fun g ↦ π₀ g) (realize J f) :=
    ⟨F.continuous,F.hermitian,F.positive,fun g ↦ F.invariant (ρ.proj g)⟩
  have hπ₀ : ∀ x, Continuous fun g ↦ π₀ g x := fun x ↦ (hπ x).comp ρ.cont
  have hA₀ : CoeffBound (Symplectic.coefficients π₀ J) p q (L.U ∘ D₀.coord) :=
    fun g ↦ hA (ρ.proj g)
  let T₀ : Symplectic.DualPair Z D₀.defining O₀ :=
    ⟨T.howe,T.basis,fun g ↦ T.implements (g.1,ρ.proj g.2)⟩
  let I₀ : MatrixIntegral dγ (Symplectic.coefficients π₀ J) (fun g ↦ O₀.coeff (1,g)) P₀ Q₀ d₀ :=
    I.pull hp
  rw [← I.pull_form hp]
  exact D₀.positive_of_pieces dγ F₀ hπ₀ L hA₀ I₀ T₀ hZ P V W hX.signature hY.signature

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
