import CombUnipotent.Analysis.QuaternionAxes
import CombUnipotent.Analysis.VacuumAxes
import CombUnipotent.Analysis.HeisenbergComposition

/-! # The signed Witt weights and the positive Cartan frame -/

noncomputable section
namespace BMSZ.Analysis.QuaternionFrames
open Heisenberg Real Weights
open QuaternionAxes (axis_surj)

/-- Two real blocks in the fixed quaternionic polarization. -/
def weights (t r : ℝ) : Coord 8 := fun i ↦ if i.val < 4 then t+r else -t+r

@[simp] theorem weights_left (t r : ℝ) (i : Fin 4) :
    weights t r (Fin.castAdd 4 i) = t+r := by simp [weights]

@[simp] theorem weights_right (t r : ℝ) (i : Fin 4) :
    weights t r (Fin.natAdd 4 i) = -t+r := by simp [weights]

private def number : Vacuum.Lines 2 ≃ Fin 8 :=
  Fintype.equivFinOfCardEq (by simp [Vacuum.Lines])

private def bins : Vacuum.Lines 2 ≃ Fin (4+4) where
  toFun p := if p.2.2 then Fin.castAdd 4 (finProdFinEquiv (p.1,p.2.1))
    else Fin.natAdd 4 (finProdFinEquiv (p.1,p.2.1))
  invFun i := Fin.addCases
    (fun j ↦ let p := (finProdFinEquiv (m := 2) (n := 2)).symm j
             (p.1,p.2,true))
    (fun j ↦ let p := (finProdFinEquiv (m := 2) (n := 2)).symm j
             (p.1,p.2,false)) i
  left_inv p := by rcases p with ⟨i,j,_|_⟩ <;> simp only [Bool.false_eq_true,↓reduceIte,Fin.addCases_left,Fin.addCases_right,Equiv.symm_apply_apply]
  right_inv i := by cases i using Fin.addCases <;> simp only [Fin.addCases_left,Fin.addCases_right,Bool.false_eq_true,↓reduceIte,Prod.mk.eta,Equiv.apply_symm_apply]

private theorem bin_value (t r : Coord 1) (p : Vacuum.Lines 2) :
    Vacuum.dilation 2 t r (number p) = |weights (t 0) (r 0) (bins p)| := by
  change |t 0 + pm (r 0) (number.symm (number p)).2.2| = _
  rw [Equiv.symm_apply_apply]
  rcases p with ⟨i,j,_|_⟩ <;> simp only [bins,Equiv.coe_fn_mk,pm,Bool.false_eq_true,↓reduceIte,weights_left,weights_right]
  rw [← abs_neg (t 0 + -r 0)]
  congr 1
  ring

/-- Rearrange the spectral matching of all sixteen lines, keeping both
copies of each opposite weight even at zero and on the diagonal wall. -/
theorem matching (t r : Coord 1) :
    ∃ (a b : Fin 4 → ℝ), Nonempty (Spectrum 2 0 t a) ∧ Nonempty (Spectrum 2 0 r b) ∧
      Nonempty (Symplectic a (fun i ↦ (b i)⁻¹) (fun i ↦ |weights (t 0) (r 0) i|)) := by
  obtain ⟨a,b,sa,sb,⟨D⟩⟩ := Vacuum.matching 2 t r
  let σ := number.symm.trans bins
  refine ⟨a,b,sa,sb,⟨⟨fun _ ↦ abs_nonneg _,D.enum.trans (Equiv.prodCongr σ (Equiv.refl Bool)),?_⟩⟩⟩
  intro p
  rw [D.value]
  have h (i : Fin 8) : Vacuum.dilation 2 t r i = |weights (t 0) (r 0) (σ i)| := by
    obtain ⟨j,rfl⟩ := number.surjective i
    simpa only [σ,Equiv.trans_apply,Equiv.symm_apply_apply] using bin_value t r j
  rw [h]
  rfl

open QuaternionAxes (V axis)

theorem signed_axis (t r : ℝ) (q p : V) (z : ℝ) :
    diagonal (weights t r) (axis q p z) =
      axis (exp (t+r) • q.1,exp (-t+r) • q.2)
        (exp (-(t+r)) • p.1,exp (-(-t+r)) • p.2) z := by
  refine Point.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) rfl
  all_goals
    change Fin (4+4) at i
    cases i using Fin.addCases <;>
      simp only [diagonal,MulEquiv.coe_mk,Equiv.coe_fn_mk,QuaternionAxes.axis,dilate,Pi.neg_apply,neg_neg,
        weights_left,weights_right,QuaternionAxes.pack_left,QuaternionAxes.pack_right,
        PiLp.smul_apply,smul_eq_mul]

theorem positive_axis (t r : ℝ) (q p : V) (z : ℝ) :
    diagonal (fun i ↦ |weights t r i|) (axis q p z) =
      axis (exp |t+r| • q.1,exp |-t+r| • q.2)
        (exp (-|t+r|) • p.1,exp (-|-t+r|) • p.2) z := by
  refine Point.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) rfl
  all_goals
    change Fin (4+4) at i
    cases i using Fin.addCases <;>
      simp only [diagonal,MulEquiv.coe_mk,Equiv.coe_fn_mk,QuaternionAxes.axis,dilate,Pi.neg_apply,neg_neg,
        weights_left,weights_right,QuaternionAxes.pack_left,QuaternionAxes.pack_right,
        PiLp.smul_apply,smul_eq_mul]

/-- Turning the second real block through a quarter circle replaces
its four signed exponents by their absolute values when t exceeds r. -/
theorem switch (turn : Implementer 8)
    (hturn : ∀ (q p : V) (z : ℝ), turn.sym (axis q p z) = axis (q.1,p.2) (p.1,-q.2) z)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (h : Point 8) :
    (if r < t then turn.sym (diagonal (weights t r) h) else diagonal (weights t r) h) =
      diagonal (fun i ↦ |weights t r i|) (if r < t then turn.sym h else h) := by
  obtain ⟨q,p,z,rfl⟩ := axis_surj h
  by_cases he : r < t
  · simp only [ite_eq_left he,signed_axis,hturn,positive_axis,abs_of_nonneg (add_nonneg ht hr),
      abs_of_nonpos (by linarith : -t+r ≤ 0),neg_neg,smul_neg]
  · simp only [ite_eq_right he,signed_axis,positive_axis,abs_of_nonneg (add_nonneg ht hr),
      abs_of_nonneg (by linarith : 0 ≤ -t+r)]

end BMSZ.Analysis.QuaternionFrames
