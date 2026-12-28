import CombUnipotent.Theory.WavefrontFourierExterior

/-! # Schwartz extension from an arbitrary real subspace -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem schwartz_extension (S : Submodule ℝ E) (f : 𝓢(S,ℂ)) :
    ∃ g : 𝓢(E,ℂ), ∀ x : S, g x.val = f x := by
  obtain ⟨T,h⟩ := S.exists_isCompl
  let b : ContDiffBump (0 : T) := ⟨1,2,one_pos,one_lt_two⟩
  have hb : HasCompactSupport (fun y ↦ (b y : ℂ)) :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let u := hb.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have e : u 0 = 1 := by
    change (b 0 : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),Complex.ofReal_one]
  let d := (S.prodEquivOfIsCompl T h).symm.toContinuousLinearEquiv
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ d (exterior f u),fun x ↦ ?_⟩
  change exterior f u ((S.prodEquivOfIsCompl T h).symm x.val) = _
  rw [Submodule.prodEquivOfIsCompl_symm_apply_left,exterior_apply]
  simp only [e,mul_one]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
