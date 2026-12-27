import CombUnipotent.Unitary.Finish

/-! # Full unitary recursion, nonvanishing and the multiplicity-one orbit -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

namespace Data
variable (D : Data) (H : D.Inputs) {t : PUP} {x : D.M.R}
include H

theorem transfer (ht : t.shape.colLens ≠ []) (p : D.Result t.descend x)
    (T : D.A.Mat t) (hT : D.A.read T = t.signData) :
    D.ModelAt t.group (D.M.step t.group t.descend.group x) T.op true := by
  obtain ⟨N,hN⟩ := D.A.matrix t.descend
  have hd := (D.test _ N.op).dual
    (H.duality.conjugate _ _ p.simple p.unitary).some
    (H.duality.signs _ N).some (p.test N hN)
  have hf := (H.completions t ht (D.M.dual t.descend.group x)).full
  obtain ⟨e⟩ := H.theta.whittaker t ht _ (H.duality.admissible _ _ p.simple)
    hf T N false (HomModel.tower D.A ht hT hN)
  obtain ⟨f,k,hne⟩ := hd
  exact ⟨e f,e k,e.injective.ne hne⟩

theorem step (ht : t.shape.colLens ≠ []) (p : D.Result t.descend x) :
    D.Result t (D.M.step t.group t.descend.group x) := by
  have hf := (H.completions t ht (D.M.dual t.descend.group x)).full
  have hy := H.duality.admissible _ _ p.simple
  obtain ⟨bd,hd⟩ := H.duality.transpose t.descend x p.simple p.bound.2
  obtain ⟨bl,hu⟩ := H.theta.upper t ht _ hy hf bd
  have hμ := H.duality.central _ _ p.simple _ p.bound.1
  rw [dual_parameter] at hμ
  have hc := H.theta.character t ht _ hy hf _ hμ
  rw [theta_parameter t ht] at hc
  exact D.finish H (H.theta.finite t ht _ hy hf) ⟨hc,bl⟩
    (upper_step hu.upper hd p.top.1) (D.transfer H ht p)

/-- The inductive part of Construction, Theorem 12.5, with the smooth
contragredient in the tensor product at every nonempty step. -/
theorem run (t : PUP) : D.Result t (D.M.run true t) := by
  generalize he : t.shape.colLens = xs
  induction xs generalizing t with
  | nil =>
    rw [D.M.run_base true he]
    exact D.base H he
  | cons a xs ih =>
    have ht : t.shape.colLens ≠ [] := by simp [he]
    have h' : t.descend.shape.colLens = xs :=
      (shift_cols t.shape).trans (congrArg List.tail he)
    rw [D.M.run_step true ht]
    exact D.step H ht (ih _ h')

end Data

end BMSZ.Theory.UnitaryLift
