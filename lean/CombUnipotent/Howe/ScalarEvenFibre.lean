import CombUnipotent.Howe.ScalarEvenValues
import CombUnipotent.Theory.GoodIntegralOscillatorTubePeak

/-! # Polynomial moments on the original compact graph -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD
open BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
open scoped Classical

open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open scoped Matrix ComplexConjugate
open SiegelLength MeasureTheory
open BMSZ.Analysis.QuotientDual BMSZ.Analysis.StarExact
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

set_option maxHeartbeats 2600000

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {L : Sections R} {m : ℕ}
variable (E : SiegelWitt.Basis u (form m))
variable (S : ScalarSection u 1 L) {r : ℝ}
  (hn : ∀ p, u.frame.native.char 1 p = ((‖(plane u.frame.native).det p‖ ^ r : ℝ) : ℂ))

/-- Squared distance to the base of the compact graph. -/
def distance (a : R.native.K) : ℂ :=
  ∑ p : Fin m × Fin m, (entry E p a - entry E p 1) * conj (entry E p a - entry E p 1)

theorem distance_continuous : Continuous (distance E) := by
  apply continuous_finsetSum
  intro j _
  have h : Continuous fun a ↦ entry E j a - entry E j 1 :=
    ((SiegelProper.continuous E).matrix_elem j.1 j.2).sub continuous_const
  exact h.mul (Complex.continuous_conj.comp h)

theorem distance_real (a : R.native.K) : conj (distance E a) = distance E a := by
  simp only [distance,map_sum,map_mul,starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem distance_mem : distance E ∈ Algebra.adjoin ℂ (Set.range (entry E)) := by
  let A' := Algebra.adjoin ℂ (Set.range (entry E))
  have hd (p : Fin m × Fin m) : (fun a ↦ entry E p a - entry E p 1) ∈ A' :=
    A'.sub_mem (Algebra.subset_adjoin (Set.mem_range_self p)) (A'.algebraMap_mem _)
  have he (p : Fin m × Fin m) : (fun a ↦ conj (entry E p a - entry E p 1)) ∈ A' := by
    simp only [entry,map_sub,real_entry]
    exact hd p
  have hf (p : Fin m × Fin m) :
      (fun a ↦ (entry E p a - entry E p 1) * conj (entry E p a - entry E p 1)) ∈ A' :=
    A'.mul_mem (hd p) (he p)
  unfold distance
  simpa only [Finset.sum_fn] using A'.sum_mem (t := Finset.univ) (fun j _ ↦ hf j)

include hn in
/-- The compact stabilizer has determinant norm one on the inducing plane. -/
theorem on_fibre (a c : R.native.K) (he : E.Z c = E.Z a) (v : L.X) :
    S.compact v c = S.compact v a := by
  let p : u.frame.native.large := ⟨c.val * a.val⁻¹,SiegelRotation.stabilizer E a c he⟩
  have hp : p.val ∈ R.native.K := R.native.K.mul_mem c.prop (R.native.K.inv_mem a.prop)
  have h := S.formula v p a
  have hx : p.val * R.native.K.subtype a = R.native.K.subtype c :=
    inv_mul_cancel_right c.val a.val
  rw [hx,S.translate,hn,SiegelRotation.volume E p hp,Real.one_rpow,Complex.ofReal_one,one_mul] at h
  exact h

include hn in
/-- The polynomial moments detect the value of the section at the identity. -/
theorem moments (v : L.X)
    (h : ∀ p : C(R.native.K,ℂ), ⇑p ∈ Algebra.adjoin ℂ (Set.range (entry E)) →
      (∫ a, p a * S.compact v a ∂R.dk) = 0) :
    S.compact v 1 = 0 := by
  let z : C(R.native.K,ℂ) := ⟨distance E,distance_continuous E⟩
  have hs : (fun a ↦ conj (z a)) ∈ Algebra.adjoin ℂ (Set.range (entry E)) := by
    change (fun a ↦ conj (distance E a)) ∈ _
    simp only [distance_real]
    exact distance_mem E
  refine Tube.FiniteFunction.at_fibre R.dk _ z (S.compact v) (distance_mem E) hs
    ((Tube.FiniteFunction.mem_nullspace ..).mpr h) 1 ?_ ?_
  · change distance E 1 = 0
    simp [distance]
  intro a ha
  exact on_fibre E S hn 1 a (fibre_point ha) v

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
