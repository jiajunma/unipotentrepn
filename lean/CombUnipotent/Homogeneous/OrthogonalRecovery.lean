import CombUnipotent.Homogeneous.QuasiEvaluation
import CombUnipotent.Construction.Recovery

/-! # Determinant and painting signs at a fixed real form -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {xs ys : DualPart}
  {b k : Analysis.Kind} {x : ℕ}

open Orbit.MYD _root_.ILS InductionStep _root_.ACResult

variable {p : Paint xs} {t : Paint (x :: xs)}

open Counting Construction DualPart

variable (hb : Realizes C b) (hi : OrbitInput xs (Counting.root b))
  (hk : p.kind = b) (hs : C.gradingSignature = p.sign)
  {e : Fin 2} (he : e.val < twists xs b)

variable {q : Paint xs} (hk' : q.kind = b) (hs' : C.gradingSignature = q.sign) {f : Fin 2}
  (ho : b = .B ∨ b = .D ∧ xs ≠ [])

def paintEpsilon : Paint xs → Fin 2
  | .plain τ .. => τ.epsilon
  | .symp .. | .orth .. => 0

include hk ho in
theorem orthogonal_plain : ∃ n : Node xs, p = Theory.ordinaryPaint n := by
  cases p with
  | plain τ w h ht => exact ⟨⟨τ,w,h,ht⟩,rfl⟩
  | symp | orth => subst b; simp [Paint.kind] at ho

include hk hk' ho in
theorem determinant_recovery (h : linearPre e p.cycle = linearPre f q.cycle) :
    e = f ∧ paintEpsilon p = paintEpsilon q ∧ p.cycle = q.cycle := by
  obtain ⟨u,rfl⟩ := orthogonal_plain hk ho
  obtain ⟨v,rfl⟩ := orthogonal_plain hk' ho
  have hu : u.kind = b := hk
  have hv : v.kind = b := hk'
  have hw : twists xs b ≠ 1 := by rw [twists,ite_eq_left ho]; decide
  rw [Theory.ordinary_cycle,Theory.ordinary_cycle] at h
  exact DualPart.prop_11_12 (u.bd_of_double (by rw [hu]; exact hw))
    (v.bd_of_double (by rw [hv]; exact hw)) (hu.trans hv.symm) h

theorem proposition_4_12 (h :
    cycleAt hb hk hs (double_permitted ho e) = cycleAt hb hk' hs' (double_permitted ho f)) :
    e = f ∧ paintEpsilon p = paintEpsilon q := by
  rw [cycleAt_eq_iff] at h
  exact (determinant_recovery hk hk' ho h).imp_right And.left

end BMSZ.Homogeneous
