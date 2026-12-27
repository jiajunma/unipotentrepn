import CombUnipotent.Analysis.PositiveOscillatorLift

/-! # A positive integral quotient for an oscillator action on a compact cover -/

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
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  {π : G →* (E →L[ℂ] E)} {J : Pairing E U} {f : E →L⋆[ℂ] U}
  (F : UnitaryForm (fun g ↦ π g) (realize J f)) (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hf : DenseRange f)
  {O : Oscillator (G' × G) l} {B : Oscillator G b} {C : Oscillator G c}
  (P : Pieces s a x y)
  (R : Oscillator.Restriction O B C)
  (L : Control a s μ)
  {K K₀ K₁ : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace K₀] [CompactSpace K₀] [TopologicalSpace K₁] [CompactSpace K₁]
  {p : Seminorm ℂ E} {q : Seminorm ℂ U}
  (hp : Continuous p) (hq : Continuous q)
  (hA : CoeffBound (Symplectic.coefficients π J) p q (L.U ∘ D.coord))
  (X : OscillatorChart K₀ b B.coeff x.kind.mult a.dim x.dim D.coord (fun _ ↦ (0 : Coord 0)))
  (Y : OscillatorChart K₁ c C.coeff y.kind.mult (linearSource a).dim y.dim D.coord
    (fun _ ↦ (0 : Coord 0)))

include F hπ hf P R hp hq hA X Y

theorem oscillator_6_15 (Z : OscillatorChart K l O.second.coeff a.kind.mult a.dim s.dim D.coord
    (fun _ ↦ (0 : Coord 0))) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I := by
  have := D.inv dg
  have : dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self dg]; infer_instance
  let W := oscillatorFamily F hπ (D.data L dg) P R hA X Y
  obtain ⟨p',q',d,I,hd,hk,H₀,hu,he⟩ := D.theorem_6_15 L W hf conjugation_dense
    (F.residual hπ B).strong C.hilbert.strong (Symplectic.target O)
    O.bar_target hp hq hA Z.op Z.cont Z.u Z.v Z.model
  exact ⟨p',q',d,I,hd,OscillatorLift.ofForm hk hu he⟩

variable {H' : Type*} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
  [T2Space H'] [MeasurableSpace H'] [BorelSpace H']
  {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
  {A' : ClassicalSpace V₁} {M' : A'.MatrixModel H'} (D' : Extension G' M' s)

theorem oscillator_10_9 (step : GrowthStep s a μ)
    (Z : OscillatorChart K l O.coeff a.kind.mult s.dim a.dim (D'.coord ∘ Prod.fst)
      (D.coord ∘ Prod.snd)) :
    ∃ p' q' d, ∃ I : MatrixIntegral dg (Symplectic.coefficients π J) (fun g ↦ O.coeff (1,g))
      p' q' d, 0 < d ∧ OscillatorLift O π f I ∧
      ∃ m : ReducedBound I.form ((Symplectic.target O).onTensor E) D'.coord s.kind.mult
        (a.dim - s.kind.nu s.dim) D'.profile,
        ∀ h z, m.act h z = (Symplectic.target O).onQuotient I h z := by
  have := D.inv dg
  have : dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self dg]; infer_instance
  let W := oscillatorFamily F hπ (D.data L dg) P R hA X Y
  obtain ⟨p',q',d,I,hd,hk,H₀,hu,he,m,hm⟩ := D.theorem_10_9 L W hf conjugation_dense
    (F.residual hπ B).strong C.hilbert.strong (Symplectic.target O)
    O.bar_target hp hq hA Z.op Z.cont Z.u Z.v step D' (fun h g y v ↦ by
      change InModel _ _ _ _ _ _ _ _ (O.coeff (1,g) (O.move.left h y) v)
      rw [← O.move.first]
      exact Z.model (h,g) y v)
  exact ⟨p',q',d,I,hd,OscillatorLift.ofForm hk hu he,m,hm⟩

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
