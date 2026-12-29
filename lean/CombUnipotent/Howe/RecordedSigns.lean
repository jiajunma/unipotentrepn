import CombUnipotent.Howe.SignedGrading
import CombUnipotent.Analysis.IntegralMarkCharacterNative

/-!
# The input and output marks in the algebraic recursion

The real compact characters of the prescribed determinant signs are
the determinant of the full matrix and that of the negative block.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open BMSZ.AC Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Analysis.Symplectic
open Theory Theory.GoodTower Construction Orbit Orbit.MYD _root_.ILS _root_.ACResult
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {xs ys : DualPart} {x : ℕ} (p : Paint (x :: xs))
  (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  {X : Type} [AddCommGroup X] [Module ℂ X] {w : MarkedCycle}

theorem input_recorded {R : HC (rowCover (SourceGroup p)) X}
    {M : HC (ClassicalLift.source (TargetGroup p) (SourceGroup p)) X}
    (h : R.Recorded Q.source ys w) (hm : HC.Signed Q.source (pre p) R M) :
    M.Recorded Q.source ys (inputMap p.before w) := by
  have ht := (actual_sheets Q.dual Q.model.howe).1
  cases e : p.before
  · rw [pre_off p e] at hm
    exact h.unchanged ht hm
  obtain ⟨ho,he⟩ := pre_on p e
  have hk (k : (SourceGroup p).native.K) : (pre p).val k.val =
      Characters.character (rowCover (SourceGroup p)) 1 1
        (ClassicalLift.compactLift Q.source.standard.line k) := by
    rw [he,Characters.character_det]
    rfl
  have hw := h.choose_spec.1.source true
  simp only [inputMap,ite_true]
  exact h.twist ht hm ho 1 1 hk hw

theorem output_recorded {T : HC (ClassicalLift.target (TargetGroup p) (SourceGroup p)) X}
    {U : HC (rowCover (TargetGroup p)) X}
    (h : T.Recorded Q.target ys w) (hu : HC.Signed Q.target (post p) T U) :
    U.Recorded Q.target ys (outputMap p.after w) := by
  cases e : p.after
  · rw [post_off p e] at hu
    exact h.unchanged (row_classical _) hu
  obtain ⟨ho,_,he⟩ := post_on p e
  have hk (k : (TargetGroup p).native.K) : (post p).val k.val =
      Characters.character (rowCover (TargetGroup p)) 0 1
        (ClassicalLift.compactLift Q.target.standard.line k) := by
    rw [he]
    exact (Characters.factor_grade (C := (TargetGroup p).space)
      ((TargetGroup p).native.defining.data.rep k) k.prop).symm
  have hw := h.choose_spec.1.twist (Or.inl rfl) (Or.inr rfl)
  have he' := h.twist (row_classical _) hu ho 0 1 hk
  simp only [pow_zero,pow_one] at he'
  exact he' hw

end BMSZ.Howe.SmoothTower
