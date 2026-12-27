import CombUnipotent.Analysis.SymplecticList

/-! # An orthogonal symplectic eigenbasis, including the fixed space -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A J : Module.End ℝ E} {n : ℕ}

abbrev Phase (l : ℕ) := EuclideanSpace ℝ (Fin l × Bool)

def turn (n : ℕ) : Module.End ℝ (Phase n) where
  toFun x := WithLp.toLp 2 fun p ↦ if p.2 then -x (p.1,false) else x (p.1,true)
  map_add' x y := by ext ⟨i,b⟩; cases b <;> simp [add_comm]
  map_smul' a x := by ext ⟨i,b⟩; cases b <;> simp

@[simp] theorem turn_q (x : Phase n) (i : Fin n) :
    turn n x (i,true) = -x (i,false) := rfl

@[simp] theorem turn_p (x : Phase n) (i : Fin n) :
    turn n x (i,false) = x (i,true) := rfl

@[simp] theorem turn_sq (x : Phase n) : turn n (turn n x) = -x := by
  ext ⟨i,b⟩
  cases b <;> simp

variable [FiniteDimensional ℝ E]

theorem Polar.family (P : Polar J A) (hn : 2 * n ≤ finrank ℝ E) : Nonempty (Family J A n) := by
  induction n with
  | zero =>
    refine ⟨(fun p ↦ Fin.elim0 p.1),0,(fun i ↦ Fin.elim0 i),?_,(fun i ↦ Fin.elim0 i),
      (fun p ↦ Fin.elim0 p.1)⟩
    exact orthonormal_iff_ite.mpr fun i ↦ Fin.elim0 i.1
  | succ n ih =>
    obtain ⟨F⟩ := ih (by omega)
    exact F.extend P (by omega)

theorem Polar.diagonal (P : Polar J A) (hn : 2 * n = finrank ℝ E) :
    ∃ (w : Coord n) (U : E ≃ₗᵢ[ℝ] Phase n), (∀ i, 0 ≤ w i) ∧
      (∀ x, U (J x) = turn n (U x)) ∧
      (∀ x i, U (A x) i = exp (pm (w i.1) i.2) * U x i) := by
  obtain ⟨F⟩ := P.family hn.le
  have hc : Fintype.card (Fin n × Bool) = finrank ℝ E := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm,hn]
  let B := OrthonormalBasis.mk F.orth
    (F.orth.linearIndependent.span_eq_top_of_card_eq_finrank' hc).ge
  have he (x : E) (i : Fin n × Bool) : B.repr x i = ⟪F.v i,x⟫_ℝ := by
    rw [OrthonormalBasis.repr_apply_apply]
    simp only [B,OrthonormalBasis.coe_mk]
  refine ⟨F.w,B.repr,F.nonneg,?_,?_⟩
  · intro x
    ext ⟨i,b⟩
    cases b
    · rw [turn_p,he,he,F.mate,P.rotate]
    · rw [turn_q,he,he,F.mate,P.skew,neg_neg]
  · intro x i
    rw [he,← P.symmetric,F.eigen,real_inner_smul_left,he]

end BMSZ.Analysis.Symplectic
