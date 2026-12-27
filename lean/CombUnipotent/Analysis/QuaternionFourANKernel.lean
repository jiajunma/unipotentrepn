import CombUnipotent.Analysis.QuaternionFourANRoot

/-! # Identifying the kernel of the action on the maximal null plane -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.AN
open Real Witt
open QMat (H pack)

def readHerm (g : G) : Herm :=
  ((pack (act g F).1.1).1.re,(pack (act g V).2.1).1.re,pack (act g V).1.1)

theorem readHerm_cont : Continuous readHerm := by
  have hc := pack.continuous.comp (eval_cont F).fst.fst
  have hd := pack.continuous.comp (eval_cont V).snd.fst
  have he := pack.continuous.comp (eval_cont V).fst.fst
  exact hc.fst.re.prodMk (hd.fst.re.prodMk he)

theorem readHerm_shift (p : Herm) : readHerm (shift p) = p := by
  simp [readHerm,act_shift,shiftOp_apply,F,V,sndVec,left_zero,left_e]
  simp [e]

theorem shift_injective : Function.Injective shift :=
  Function.LeftInverse.injective readHerm_shift

theorem bottom {g : G} (h : Shape g 1 1 0) (x : Space) :
    (act g x).1.2 = x.1.2 ∧ (act g x).2.2 = x.2.2 := by
  have he : g E = E := h.line.trans (one_smul _ _)
  have hu : g U = U := h.plane.trans (by rw [spaceForm.R_zero,zero_add,one_smul])
  have h₁ := spaceForm.invariance g E x
  have h₂ := spaceForm.invariance g U x
  rw [he] at h₁
  rw [hu] at h₂
  change form E (J (act g x)) = form E (J x) at h₁
  change form U (J (act g x)) = form U (J x) at h₂
  rw [form_E,form_E] at h₁
  rw [form_U,form_U] at h₂
  exact ⟨pack.injective h₁,pack.injective h₂⟩

theorem diag_read {p : Quat} (hp : adj p = p) :
    p = p.1.re • e := by rw [← QMat.center_eq,QMat.self_adj hp]

theorem skew_read {g : G} (h : Shape g 1 1 0) :
    pack (act g F).1.1 = (readHerm g).1 • e ∧
    pack (act g V).2.1 = (readHerm g).2.1 • e ∧
    pack (act g F).2.1 = adj (readHerm g).2.2 := by
  obtain ⟨hf₁,hf₂⟩ := bottom h F
  obtain ⟨hv₁,hv₂⟩ := bottom h V
  have hf : form (act g F) (J (act g F)) = form F (J F) := spaceForm.invariance g F F
  have hv : form (act g V) (J (act g V)) = form V (J V) := spaceForm.invariance g V V
  have he : form (act g V) (J (act g F)) = form V (J F) := spaceForm.invariance g V F
  rw [cross_J,cross_J,cross,cross,hf₁,hf₂] at hf
  rw [cross_J,cross_J,cross,cross,hv₁,hv₂] at hv
  rw [form,form,pair,pair,pair,pair,J,J₂,J₂,hf₁,hf₂,hv₁,hv₂] at he
  have hn (x y : Quat) : mul x (-y) = - mul x y := by
    simpa only [neg_one_smul] using mul_smul_right (-1) x y
  simp only [F,V,sndVec,J,J₂,Prod.fst_zero,Prod.snd_zero,map_zero,map_neg,
    pack.apply_symm_apply,QMat.adj_zero,QMat.adj_e,QMat.zero_mul,QMat.mul_zero,
    QMat.e_mul,mul_e,add_zero,zero_add,QMat.adj_adj,sub_zero,sub_eq_zero,neg_zero,
    add_neg_eq_zero,hn] at hf hv he
  exact ⟨diag_read hf,diag_read hv,he.symm⟩

theorem kernel_eq {g : G} (h : Shape g 1 1 0) : g = shift (readHerm g) := by
  obtain ⟨hf₁,hf₂⟩ := bottom h F
  obtain ⟨hv₁,hv₂⟩ := bottom h V
  obtain ⟨u,v,w⟩ := skew_read h
  refine basis_ext (h.line.trans (shift_shape (readHerm g)).line.symm)
    (h.plane.trans (shift_shape (readHerm g)).plane.symm) ?_ ?_
  · rw [act_shift,shiftOp_apply]
    refine Prod.ext (Prod.ext (pack.injective ?_) hf₁) (Prod.ext (pack.injective ?_) hf₂)
    · simpa [F,sndVec,left_zero] using u
    · simpa [F,sndVec,left_e] using w
  · rw [act_shift,shiftOp_apply]
    refine Prod.ext (Prod.ext (pack.injective ?_) hv₁) (Prod.ext (pack.injective ?_) hv₂)
    · simp [V,sndVec,left_e,readHerm]
    · simpa [V,sndVec,left_zero] using v

end BMSZ.Analysis.Principal.Model.QFour.AN
