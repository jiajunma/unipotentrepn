import CombUnipotent.Howe.ScalarSymSpectrum
import CombUnipotent.Theory.SiegelSymActualModel

/-! # Recover the symmetric directions from the actual determinant exponent -/

noncomputable section
namespace BMSZ.Theory.SiegelSymGeometry
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.OpenCell Analysis.OpenCell.Compact ClassicalGroup.Family
open GoodIntegral GoodIntegral.OscillatorChoice.Rallis SiegelSymSpectrum
open GradeBasis
open SiegelSymCasimir (edge shiftDirection)
open MvPolynomial
open Complex (I)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_left dk_inv
  NativePlane.locally_small NativePlane.locally_large
open scoped Classical ComplexConjugate Matrix
set_option maxHeartbeats 2200000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n α : ℕ}

/-- Combining two lifted real directions gives the exact complex shift. -/
theorem shift_extract (D : Picture B n) (b : Bool) (a : ℤ) (x : R.native.K) (i : Fin n)
    (α : ℕ) (p : Polynomials n) :
    response (n+1) (exponent α b a) i 1 (D.point b x) p +
      I * response (n+1) (exponent α b a) i I (D.point b x) p =
      -eval (D.point b x) (shiftDirection (signedShift n α b) a i p) := by
  have e : (((n+1:ℕ):ℂ) + exponent α b a) / 2 = (signedShift n α b : ℂ)/2 - 2*a := by
    cases b <;> simp [signedShift,exponent] <;> ring
  rw [response,response,mul_add,add_add_add_comm,combine_rate,
    ← mul_assoc I,← add_mul,combine_slope,e]
  rw [shiftDirection,edge,smul_eq_C_mul,map_add,map_mul,map_ofNat,map_mul,eval_C,map_mul,D.at_entry]
  change _ = -(2 * _ + _ * (D.point b x (i,i) * _))
  ring

namespace Adapted
variable {D : Picture B n} (E : Adapted D)
  (hψ : u.frame.native.Natural ψ)
  (power : ∀ p, u.frame.native.char ψ p ^ 4 = ((‖SiegelCharacter.determinant u.frame.native p‖ : ℂ)^2)^(n+1))
  (hδ : D.δ = delta R) (h : ∀ x, D.twist x ^ 4 = D.δ x ^ α)

include E power hδ h in
/-- The radial factor comes from the actual lower block. The angular
factor uses the compact extension on this plane. -/
theorem shift_identity (b : Bool) (a : ℤ) (x : R.native.K) (g : R.G) :
    amplitude D b a x g ^ 4 * (E.det b x g * conj (E.det b x g))^(n+1) =
      (conj (E.det b x g) / E.det b x g) ^ exponent α b a := by
  obtain ⟨p,y,he,_,hv⟩ := E.evaluate x g
  have ht : ‖E.det b x g‖ = ‖(E.move E.bottom x g).det‖ := by
    cases b <;> simp [det,Tube.star]
  have hr : (u.frame.native.char ψ p)^4 * (E.det b x g * conj (E.det b x g))^(n+1) = 1 := by
    rw [power,Complex.mul_conj,Complex.normSq_eq_norm_sq,ht,Complex.ofReal_pow,
      ← mul_pow,← mul_pow,mul_comm,← Complex.ofReal_mul,E.reciprocal he,Complex.ofReal_one,
      one_pow,one_pow]
  rw [amplitude,hv,vacuum_eval,div_pow,mul_pow,mul_div_assoc,E.angular he b a hδ h,
    mul_right_comm,hr,one_mul]

include E hψ power hδ h in
/-- Recover an actual derivative vector by differentiating compact evaluations. -/
theorem shift_hit (b : Bool) (a : ℤ) {i : Fin n} {c : ℂ}
    (g : E.Blocks i (Tube.star b c)) (p : Polynomials n) :
    ∃ w ∈ SiegelBarrier.first L (ℂ ∙ D.embed b a p), ∀ x,
      B.compact w x = line D b a x *
        response (n+1) (exponent α b a) i c (D.point b x) p := by
  obtain ⟨d⟩ := Directional.native_multiplication u
  obtain ⟨w,hw⟩ := Directional.induced_first B d hψ.continuous _ g.direction (D.embed b a p)
  refine ⟨w,Submodule.subset_span ⟨_,Submodule.mem_span_singleton_self _,g.path,
    g.direction.zero,g.direction.cont,hw⟩,fun x ↦ ?_⟩
  have hd : HasDerivAt (fun t ↦ amplitude D b a x (g.path t))
      (slope (n+1) (exponent α b a) (conj c * D.point b x (i,i))) 0 := by
    refine slope_of_power ?_ ?_ (amplitude_smooth D b a x hψ g.path g.direction)
      (E.tangent b x g) (fun t ↦ E.shift_identity power hδ h b a x (g.path t))
    · rw [g.direction.zero,amplitude_one]
    rw [g.direction.zero,E.det_one]
  have ht := hd.fun_mul (E.polynomial b x g p)
  rw [g.direction.zero,E.initial,amplitude_one,one_mul] at ht
  apply (hw ((ContinuousMap.evalCLM ℂ x).comp B.compact)).unique
  change HasDerivAt (fun t ↦ B.compact (L.τ (g.path t) (D.embed b a p)) x) _ 0
  simp_rw [E.moving b x]
  exact ht.const_mul _

include E hψ power hδ h in
/-- The lifts of the real and imaginary curves supply the two first derivatives. -/
theorem shift_boosts (S : Standard E.toFrame) (C : R.CoverData) : D.ShiftBoosts α := by
  intro b a i p _
  obtain ⟨v,hv,ev⟩ := E.shift_hit hψ power hδ h b a (c := 1) (E.realize S C i _) p
  obtain ⟨w,hw,ew⟩ := E.shift_hit hψ power hδ h b a (c := I) (E.realize S C i _) p
  have he : v + I • w = -D.embed b a (shiftDirection (signedShift n α b) a i p) := by
    apply B.inj
    apply ContinuousMap.ext
    intro x
    rw [map_add,map_smul,map_neg,add_apply,smul_apply,_root_.neg_apply,smul_eq_mul,ev,ew,
      mul_left_comm I,← mul_add,shift_extract,D.evaluate,mul_neg]
    rfl
  have hvw := Submodule.add_mem _ hv (Submodule.smul_mem _ I hw)
  rw [he] at hvw
  exact (Submodule.neg_mem_iff _).mp hvw

end Adapted
end BMSZ.Theory.SiegelSymGeometry
