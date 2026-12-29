import CombUnipotent.Howe.PolynomialBracket
import CombUnipotent.AC.Full
import CombUnipotent.Analysis.IntegralFockDualAxis

/-!
# The two target actions in the full polynomial model

Use only injectivity of the polarization chart for the group law.
No orbit in either moment map is fixed. Lie covariance is that of
the quantized action on the entire complex Heisenberg space.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}

namespace Model

variable (Z : Model s t α β b)

def targetLie : P.g →ₗ[ℂ] Module.End ℂ (Pol ι) :=
  (Quantization.quadratic (P.howeSpace Q Z.chart.dual) Z.oscillator.op).comp
    ((Schrodinger.pushTarget V).comp P.g.subtype)

theorem targetLie_apply (A : P.g) : Z.targetLie A = Z.omegaLeft A := by
  change Quantization.quantize _ _ (Schrodinger.pushTarget V A.val) = _
  rw [Schrodinger.pushTarget_eq]
  rfl

theorem omega_bracket (A B : P.g) :
    Z.omegaLeft (bracket A B) = Z.omegaLeft A * Z.omegaLeft B - Z.omegaLeft B * Z.omegaLeft A := by
  have he : Fock.lie (bracket A B).val (0 : Module.End ℂ V) =
      Fock.lie A.val 0 * Fock.lie B.val 0 - Fock.lie B.val 0 * Fock.lie A.val 0 := by
    ext f x
    simp [Fock.lie_apply,bracket]
  unfold omegaLeft Oscillator.derived
  rw [he]
  exact (Z.oscillator.ccr Z.chart.dual Z.onto).bracket rfl
    (lie_mem Z.chart.dual A.prop Q.g.zero_mem) _

include Z in
omit [FiniteDimensional ℂ V] in
theorem move_one (p : Pol ι) : b.move 1 p = p := by
  obtain ⟨q,hq,h⟩ := Z.actions.target 1
  apply MvPolynomial.funext
  intro z
  have he : q z = z := by
    apply Z.chart.injective
    rw [hq,inv_one,map_one]
    rfl
  rw [h,he,map_one,one_mul]

include Z in
omit [FiniteDimensional ℂ V] in
theorem move_mul (k l : H) (p : Pol ι) :
    b.move (k*l) p = b.move k (b.move l p) := by
  obtain ⟨q,hq,h⟩ := Z.actions.target k
  obtain ⟨r,hr,h'⟩ := Z.actions.target l
  obtain ⟨w,hw,h''⟩ := Z.actions.target (k*l)
  apply MvPolynomial.funext
  intro z
  have he : w z = r (q z) := by
    apply Z.chart.injective
    rw [hw,hr,hq,mul_inv_rev,map_mul]
    ext x
    rfl
  rw [h'',h,h',he,map_mul,mul_assoc]

set_option maxHeartbeats 900000 in
theorem omega_covariant (k : H) (A : P.g) (p : Pol ι) :
    b.move k (Z.omegaLeft A p) =
      Z.omegaLeft ⟨(t.rep k).conj A.val,P.conj_mem_g (t.compact k).1 A.prop⟩ (b.move k p) := by
  let T := coeffOp (of_pullback α β Z.src) (b.move k)
  let A' : P.g := ⟨(t.rep k).conj A.val,P.conj_mem_g (t.compact k).1 A.prop⟩
  refine DFunLike.congr_fun (show T * Z.omegaLeft A = Z.omegaLeft A' * T from ?_) p
  unfold omegaLeft Oscillator.derived
  refine Quantization.covariant (howeAction (t.rep k,1))
    (P.howeAction_mem_isometryGroup Q Z.chart.dual (t.compact k).1 Q.isometryGroup.one_mem) T ?_ ?_
  · obtain ⟨q,hq,h⟩ := Z.actions.target k
    exact Z.oscillator.action (A := T) (c := t.vacuum k) (q := q) h
      (fun z ↦ by
        rw [hq,map_inv]
        ext x
        exact congrArg (β z) ((t.rep k).apply_symm_apply x))
      Z.chart.dual Z.onto
      (fun x ↦ (P.howeAction_mem_polarization_iff Q (t.compact k) Q.complexK.one_mem x).mpr)
      (fun x ↦ (P.howeAction_mem_creation_iff Q (t.compact k) Q.complexK.one_mem x).mpr)
      (P.homB_howeAction Q (t.compact k).1 Q.isometryGroup.one_mem)
  intro f
  ext x
  simp [lie_apply,howeAction_apply,A']

end Model
end BMSZ.AC
