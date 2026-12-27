import CombUnipotent.Analysis.PrincipalWittAxis

/-!
# The two preserved quaternionic forms and the Lorentz determinant
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Witt Plane Polar

variable {d : ℕ} (P : Axis d)

def Axis.J : Mat := ((0,e),(P.sign • e,0))

def Axis.quadratic (Q : Mat) : Mat := prod (prod Q P.J) Q

theorem Axis.off (Q : Mat) : prod Q P.J =
    ((P.sign • Q.1.2,Q.1.1),(P.sign • Q.2.2,Q.2.1)) := by
  simp [J,prod,mul_zero,mul_smul_right,mul_e]

theorem Axis.last (x y : ℝ) (z : Quat) :
    (P.quadratic (herm x y z)).2.2 = y • (P.sign • z + adj z) := by
  rw [quadratic,P.off]
  simp only [prod,herm,mul_smul_left,center_mul,mul_center,smul_add]
  rw [smul_comm P.sign y]

theorem Axis.value (v : X d) : P.quadratic (P.embed v) = Plane.norm v • P.J := by
  let z := P.put v.2.2
  have hn : P.sign • z = -adj z := by rw [show adj z = _ from P.condition _,neg_neg]
  have ha : mul (P.sign • z) z = -(sqLen v.2.2 • e) := by
    rw [hn,mul_neg_left,adj_self_mul,center_eq,show size z = _ from P.isometry _]
  have hb : mul (adj z) (adj z) = -(P.sign • (sqLen v.2.2 • e)) := by
    have h : mul (adj z) (adj z) = mul (adj z) (-(P.sign • z)) := by
      rw [hn,neg_neg]
    rw [h,← neg_one_smul ℝ (P.sign • z),mul_smul_right,mul_smul_right,
      adj_self_mul,center_eq,show size z = _ from P.isometry _,neg_one_smul]
  rw [quadratic,P.off]
  apply Prod.ext
  · apply Prod.ext
    · change mul (P.sign • z) (center v.1) + mul (center v.1) (adj z) = Plane.norm v • (0:Quat)
      rw [mul_center,center_mul,hn,smul_neg,neg_add_cancel,smul_zero]
    · change mul (P.sign • z) z + mul (center v.1) (center v.2.1) = Plane.norm v • e
      rw [ha,center_mul,center_eq,Plane.norm]
      module
  · apply Prod.ext
    · change mul (P.sign • center v.2.1) (center v.1) + mul (adj z) (adj z) =
        Plane.norm v • (P.sign • e)
      rw [hb,mul_smul_left,center_mul,center_eq,Plane.norm]
      module
    · change mul (P.sign • center v.2.1) z + mul (adj z) (center v.2.1) = Plane.norm v • (0:Quat)
      rw [mul_smul_left,center_mul,mul_center,smul_comm P.sign v.2.1,hn,smul_neg,
        neg_add_cancel,smul_zero]

theorem Axis.defect {M : Mat} {c : ℝ} (hm : starM M = M)
    (h : P.quadratic M = c • P.J) (hy : M.2.2.1.re ≠ 0) :
    adj M.1.2 = -(P.sign • M.1.2) := by
  have h' : (P.quadratic (herm M.1.1.1.re M.2.2.1.re M.1.2)).2.2 = 0 := by
    rw [← recover_herm hm,h]
    simp [J]
  rw [P.last,smul_eq_zero] at h'
  exact eq_neg_of_add_eq_zero_right (h'.resolve_left hy)

theorem Axis.norm_unique {a b : ℝ} (h : a • P.J = b • P.J) : a = b := by
  have h' := congrArg (fun M : Mat ↦ M.1.2.1.re) h
  simpa [J,e] using h'

structure Preserves (A : Mat) : Prop where
  right : prod (prod A P.J) (starM A) = P.J
  left : prod (prod (starM A) P.J) A = P.J

namespace Preserves
variable {P} {A : Mat} (h : Preserves P A)

include h in
theorem conjugate (v : X d) :
    P.quadratic (congruence A (P.embed v)) = Plane.norm v • P.J := by
  have he : P.quadratic (congruence A (P.embed v)) =
      prod (prod A (P.quadratic (P.embed v))) (starM A) := by
    have hl := h.left
    rw [prod_assoc] at hl
    simp only [Axis.quadratic,congruence,prod_assoc]
    rw [← prod_assoc P.J A,← prod_assoc (starM A),hl]
  rw [he,P.value,prod_smul_right,prod_smul_left,h.right]

theorem diagonal (A : Mat) :
    (congruence A unit).2.2 = center (size A.2.1 + size A.2.2) := by
  rw [congruence,prod_unit]
  simp only [prod,starM,mul_adj,center_add]

include h in
theorem positive : 0 < (congruence A unit).2.2.1.re := by
  rw [diagonal]
  change 0 < size A.2.1 + size A.2.2
  by_contra! hz
  have h₁ := size_zero A.2.1 (by linarith [size_nonneg A.2.1,size_nonneg A.2.2])
  have h₂ := size_zero A.2.2 (by linarith [size_nonneg A.2.1,size_nonneg A.2.2])
  have e := congrArg (fun M : Mat ↦ M.1.2.1.re) h.right
  rw [P.off] at e
  simp [prod,starM,h₁,h₂,adj_zero,mul_zero,Axis.J,Model.e] at e

include h in
theorem stable (v : X d) :
    P.embed (P.extract (congruence A (P.embed v))) = congruence A (P.embed v) := by
  let M := congruence A (P.embed v)
  have hs : starM M = M := congr_self A _ (P.self v)
  have he : adj M.1.2 = -(P.sign • M.1.2) := by
    by_cases hy : M.2.2.1.re = 0
    · let N := congruence A unit
      have hn : starM N = N := by
        unfold N
        rw [← P.base_eq]
        exact congr_self A _ (P.self _)
      have hz : adj N.1.2 = -(P.sign • N.1.2) :=
        P.defect hn (c := Plane.norm (base : X d)) (by
          unfold N; rw [← P.base_eq]; exact h.conjugate _) h.positive.ne'
      have hsum : M+N = congruence A (P.embed (v+base)) := by
        rw [P.embed_add,P.base_eq,congr_add]
      have hi : starM (M+N) = M+N := by rw [hsum]; exact congr_self _ _ (P.self _)
      have hx := P.defect hi (c := Plane.norm (v+base)) (by rw [hsum]; exact h.conjugate _)
        (by simp [hy,N,h.positive.ne'])
      simp only [Prod.fst_add,Prod.snd_add,adj_add,hz,smul_add,neg_add] at hx
      exact add_right_cancel hx
    · exact P.defect hs (h.conjugate _) hy
  change herm M.1.1.1.re M.2.2.1.re (P.put (P.get M.1.2)) = M
  rw [P.write _ he,← recover_herm hs]

include h in
theorem norm_eq (v : X d) :
    Plane.norm (P.extract (congruence A (P.embed v))) = Plane.norm v := by
  apply P.norm_unique
  rw [← P.value,h.stable,h.conjugate]

end Preserves
end BMSZ.Analysis.Principal.Model.QMat
