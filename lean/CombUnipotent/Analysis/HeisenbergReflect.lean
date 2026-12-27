import CombUnipotent.Analysis.HeisenbergNormalize

/-! # An anti-unitary symmetry of the Schrödinger representation -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory
open scoped InnerProductSpace SchwartzMap

variable {l : ℕ}

namespace Implementer

def flipP (l : ℕ) : Point l ≃* Point l where
  toFun a := ⟨a.q,-a.p,-a.z⟩
  invFun a := ⟨a.q,-a.p,-a.z⟩
  left_inv a := by simp
  right_inv a := by simp
  map_mul' a b := by
    simp only [Point.mul_def,neg_add,
      show ∀ v w : Coord l, dot (-v) w = -dot v w by
        intros; simp [dot,Finset.sum_neg_distrib]]
    congr 1
    ring

theorem flip_flip (a : Point l) : flipP l (flipP l a) = a := (flipP l).symm_apply_apply _

theorem rho_bar (a : Point l) (u : Model l) :
    bar (rho a u) = rho (flipP l a) (bar u) := by
  have h : phase (flipP l a) = fun x ↦ -phase a x := by
    ext x
    change phase ⟨a.q,-a.p,-a.z⟩ x = _
    simp only [phase,show ∀ v w : Coord l, dot (-v) w = -dot v w by
      intros; simp [dot,Finset.sum_neg_distrib]]
    ring
  ext x
  rw [bar_apply,rho_apply,rho_apply,bar_apply,star_mul,h,mul_comm (star (u _))]
  have e (z : ℝ) : star (chi z) = chi (-z) := by
    rw [chi,chi,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
      Complex.conj_I,Complex.ofReal_neg,neg_mul,mul_neg]
  rw [e]
  rfl

theorem pairing_bar (u v : Model l) : pairing (bar u) (bar v) = star (pairing u v) := by
  rw [pairing,pairing,← starRingEnd_apply,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp

variable (T R : Implementer l)

def conjugate : Implementer l where
  op := ContinuousLinearEquiv.ofContinuousLinearMap T.dual T.undo.dual
    (by
      ext1 u
      change bar (T.op (bar (bar (T.op.symm (bar u))))) = u
      rw [bar_bar,T.op.apply_symm_apply,bar_bar])
    (by
      ext1 u
      change bar (T.op.symm (bar (bar (T.op (bar u))))) = u
      rw [bar_bar,T.op.symm_apply_apply,bar_bar])
  sym := ((flipP l).trans T.sym).trans (flipP l)
  iso u v := by
    change pairing (bar (T.op (bar u))) (bar (T.op (bar v))) = _
    rw [pairing_bar,T.iso,pairing_bar,star_star]
  cov a u := by
    change bar (T.op (bar (rho a u))) =
      rho (flipP l (T.sym (flipP l a))) (bar (T.op (bar u)))
    rw [rho_bar,T.cov,rho_bar]

def reflect := R.transport T.conjugate

theorem reflect_op (u : Model l) :
    (T.reflect R).op u = R.op.symm (bar (T.op (bar (R.op u)))) := rfl

theorem reflect_value (hr : R.UnitaryFrame) : (T.reflect R).value = star T.value := by
  unfold value reflect
  rw [R.transport_vacuum _ hr]
  change pairing (bar (T.op (bar _))) _ = _
  rw [bar_vector]
  exact (show pairing (bar (T.op (Vacuum.vector l))) (Vacuum.vector l) = _ by
    simpa only [bar_vector] using pairing_bar (T.op (Vacuum.vector l)) (Vacuum.vector l))

theorem reflect_eq (hr : R.UnitaryFrame) (ht : T.Positive)
    (he : ∀ a, flipP l (R.sym (T.sym a)) = T.sym (flipP l (R.sym a))) (u : Model l) :
    (T.reflect R).op u = T.op u := by
  refine unique_pos _ _ (fun a ↦ ?_) ?_ ht u
  · apply R.sym.injective
    rw [reflect,transport_sym,MulEquiv.apply_symm_apply]
    change flipP l (T.sym (flipP l (R.sym a))) = _
    rw [← he,flip_flip]
  · obtain ⟨b,hb,h⟩ := ht
    exact ⟨b,hb,by rw [reflect_value _ _ hr,h,Complex.star_def,Complex.conj_ofReal]⟩

theorem reflect_trans (S : Implementer l) (u : Model l) :
    ((T.trans S).reflect R).op u = (S.reflect R).op ((T.reflect R).op u) := by
  rw [reflect_op,reflect_op,reflect_op,R.op.apply_symm_apply,bar_bar]
  rfl

end Implementer

end BMSZ.Analysis.Heisenberg
