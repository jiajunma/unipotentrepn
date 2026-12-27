import CombUnipotent.Analysis.PositivePhase

/-! # Eliminating the scalar and tensor hypotheses in the common source restriction -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Oscillator
open MeasureTheory Symplectic

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {l b c : ℕ} {O : Oscillator (H × G) l} {B : Oscillator G b} {C : Oscillator G c}
  {K : Type*} [TopologicalSpace K] {k N M : ℝ} {n : ℕ} {t : G → Coord n}

def phaseChart (χ : UnitaryCharacter G)
    (D : OscillatorChart K b B.coeff k N M t (fun _ ↦ (0 : Coord 0))) :
    OscillatorChart K b (B.phase χ).coeff k N M t (fun _ ↦ (0 : Coord 0)) where
  op := D.op
  cont := D.cont
  u := D.u
  v := D.v
  model g y u := by
    obtain ⟨w,z,i,j,hw,hz,he⟩ := D.model g y u
    refine ⟨w,χ.val g * z,i,j,hw,by rw [norm_mul,χ.unit,hz,one_mul],?_⟩
    have h : (B.phase χ).coeff g y u = χ.val g * B.coeff g y u := by
      change pairing (χ.val g • (B.atPoint g).op y) (bar u) =
        χ.val g * pairing ((B.atPoint g).op y) (bar u)
      rw [pairing_wave,pairing_wave,map_smul,inner_smul_right]
    rw [h,he,← integral_const_mul]
    simp only [schrodinger,mul_assoc]

theorem restriction_of_motion (A : Kernel.Orth b c l) (U : Implementer l)
    (hm : ∀ g : G, Kernel.Motion A ((Kernel.change U O).atPoint (1,g))
      (B.atPoint g) (C.atPoint g)) :
    ∃ χ : UnitaryCharacter G, Nonempty (Restriction O (B.phase χ) C) := by
  obtain ⟨χ,hχ⟩ := Kernel.discrepancy A (Kernel.change U O).second B C hm
  refine ⟨χ,⟨⟨(Kernel.identify A).trans U.op,fun x y ↦
    (wave_isometry _ _ (U.iso _ _)).trans (Kernel.identify_norm A x y),?_⟩⟩⟩
  intro g x y
  have h := hχ g x y
  change U.op.symm ((O.atPoint (1,g)).op (U.op (Kernel.identify A (pureTensor x y)))) =
      χ.val g • Kernel.identify A (pureTensor ((B.atPoint g).op x) ((C.atPoint g).op y)) at h
  apply U.op.symm.injective
  change U.op.symm ((O.atPoint (1,g)).op (U.op (Kernel.identify A (pureTensor x y)))) =
    U.op.symm (U.op (Kernel.identify A (pureTensor (χ.val g • (B.atPoint g).op x)
      ((C.atPoint g).op y))))
  rw [U.op.symm_apply_apply,h,← map_smul]
  exact congrArg (Kernel.identify A)
    (map_smul (CompletedTensor.pure.flip ((C.atPoint g).op y)) (χ.val g) ((B.atPoint g).op x)).symm

end BMSZ.Analysis.Heisenberg.Oscillator
