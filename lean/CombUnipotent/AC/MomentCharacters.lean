import CombUnipotent.AC.TraceClosure
import CombUnipotent.AC.CharacterImage
import CombUnipotent.AC.PairedIncoming
import CombUnipotent.AC.TensorLength
import CombUnipotent.AC.WeylCharacters
import CombUnipotent.AC.MomentScale
import CombUnipotent.AC.QuadraticPoints

/-! # Evaluation of the two moment symbols at one joint vector

The signed trace has the sign of the target. Use its phase on both
moments, and reverse only the source action.
-/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module Howe ClassicalSpace Analysis.SectionTen.Moment Fock
open Orbit Orbit.Levi Counting.Continuation Theory.Annihilator Symbols
open UniversalEnvelopingAlgebra Saturation.Rees
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [AddCommGroup X] [Module ℂ X]
  (P : ClassicalSpace V) (Q : ClassicalSpace W)

def halfLeft (f : V →ₗ[ℂ] W) : Dual ℂ (matrixLie P) :=
  tracePoint P ((2 : ℂ)⁻¹ • P.momentLeft Q f)

def halfRight (f : V →ₗ[ℂ] W) : Dual ℂ (matrixLie Q) :=
  tracePoint Q ((2 : ℂ)⁻¹ • P.momentRight Q f)

omit [FiniteDimensional ℂ W] in
/-- Precomposition acts by minus right multiplication. -/
theorem left_phase (f : V →ₗ[ℂ] W) (z : matrixLie P) :
    (-2 : ℂ) * halfLeft P Q (phase P.d • f) z =
      P.homB Q f (Fock.lie z.val 0 f) := by
  change (-2 : ℂ) * LinearMap.trace ℂ V
    (((2 : ℂ)⁻¹ • P.momentLeft Q (phase P.d • f)) * z.val) = _
  rw [((phase_joint P Q).2 f).1,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,homB_apply,lie_apply,LinearMap.zero_comp,zero_sub,
    LinearMap.comp_neg,map_neg,← LinearMap.comp_assoc]
  change -2 * ((2 : ℂ)⁻¹ * (P.d * LinearMap.trace ℂ V (P.momentLeft Q f * z.val))) =
    P.d * -LinearMap.trace ℂ V (P.momentLeft Q f * z.val)
  ring

/-- The antipode cancels the sign in the raw source symbol. -/
theorem right_phase (f : V →ₗ[ℂ] W) (z : matrixLie Q) :
    (-2 : ℂ) * halfRight P Q (phase P.d • f) z =
      - P.homB Q f (Fock.lie 0 z.val f) := by
  change (-2 : ℂ) * LinearMap.trace ℂ W
    (((2 : ℂ)⁻¹ • P.momentRight Q (phase P.d • f)) * z.val) = _
  rw [((phase_joint P Q).2 f).2,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,homB_apply,lie_apply,LinearMap.comp_zero,sub_zero,
    ← LinearMap.comp_assoc,LinearMap.trace_comp_comm' f ((P.bilAdjoint Q f).comp z.val),
    ← LinearMap.comp_assoc]
  change -2 * ((2 : ℂ)⁻¹ * (P.d * LinearMap.trace ℂ W (P.momentRight Q f * z.val))) =
    -(P.d * LinearMap.trace ℂ W (P.momentRight Q f * z.val))
  ring

variable {P Q} (hd : P.IsHoweDual Q)
  {ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR (P.howeSpace Q hd) ρ) [Nontrivial X]

abbrev reverseSource : algebra Q →ₗ[ℂ] (weyl h).algebra :=
  (sourceIn hd h).toLinearMap.comp (antipode (matrixLie Q))

theorem target_order (u : algebra P) (hu : u ∈ (pbw P).V) :
    targetIn hd h u ∈ weylPieces (weyl h).restrict 2 :=
  target_degree hd h ⟨u,hu,rfl⟩

theorem source_order (u : algebra Q) (hu : u ∈ (pbw Q).V) :
    reverseSource hd h u ∈ weylPieces (weyl h).restrict 2 :=
  source_degree hd h ⟨_,antipode_first hu,rfl⟩

abbrev leftSymbols :=
  lieSymbols (AV.enveloping (matrixLie P)) (weylPieces (weyl h).restrict)
    (weyl_mono _) (targetIn hd h).toLinearMap (target_order hd h)

abbrev rightSymbols :=
  lieSymbols (AV.enveloping (matrixLie Q)) (weylPieces (weyl h).restrict)
    (weyl_mono _) (reverseSource hd h) (source_order hd h)

/-- Both Lie evaluations use the same phased vector, for every character. -/
theorem moment_characters (χ : weylFibre (weyl h).restrict →ₐ[ℂ] ℂ) :
    ∃ f : V →ₗ[ℂ] W, χ.toLinearMap.comp (leftSymbols hd h) = halfLeft P Q f ∧
      χ.toLinearMap.comp (rightSymbols hd h) = halfRight P Q f := by
  obtain ⟨f,⟨_,ev⟩,_⟩ := weyl_character (weyl h).restrict χ (P.howeSpace Q hd).nondegenerate
  refine ⟨phase P.d • f,?_,?_⟩
  · apply LinearMap.ext
    intro z
    change χ (symbol (weylPieces (weyl h).restrict) (weyl_mono _) 2
      ⟨targetIn hd h (ι ℂ z),target_order hd h _ ((AV.enveloping (matrixLie P)).gen z).prop⟩) = _
    refine (ev 2 (targetIn hd h (ι ℂ z))
      (target_order hd h _ ((AV.enveloping (matrixLie P)).gen z).prop)).trans ?_
    apply mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0)
    rw [left_phase]
    exact (weyl h).restrict.quadratic_symbol (P.howeSpace Q hd).nondegenerate
      ((weyl h).restrict_full.ge trivial) (target_moves hd h z) f
  · apply LinearMap.ext
    intro z
    change χ (symbol (weylPieces (weyl h).restrict) (weyl_mono _) 2
      ⟨reverseSource hd h (ι ℂ z),source_order hd h _ ((AV.enveloping (matrixLie Q)).gen z).prop⟩) = _
    have e : reverseSource hd h (ι ℂ z) = -sourceIn hd h (ι ℂ z) := by
      change sourceIn hd h (antipode _ _) = _
      rw [antipode_letter,map_neg]
    refine (ev 2 (reverseSource hd h (ι ℂ z))
      (source_order hd h _ ((AV.enveloping (matrixLie Q)).gen z).prop)).trans ?_
    rw [e,map_neg,Pi.neg_apply]
    apply mul_left_cancel₀ (by norm_num : (-2 : ℂ) ≠ 0)
    rw [right_phase,mul_neg]
    exact congrArg Neg.neg ((weyl h).restrict.quadratic_symbol (P.howeSpace Q hd).nondegenerate
      ((weyl h).restrict_full.ge trivial) (source_moves hd h z) f)

end BMSZ.AC.IdealTransfer
