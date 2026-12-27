import CombUnipotent.Cayley.RowDeterminant
import CombUnipotent.Analysis.IntegralLeviBijection

/-! # Express the markings in (9.16) by restriction to the actual multiplicity spaces -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind} (hs : RowType C s 0) {n : ℕ} {z : ℂ}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}

def lift (p : Cover G C) (g : G) (hg : PolarOrbit.Central C t.X (p.rep g)) : Central t :=
  ⟨p.rep g,p.compact _,hg.commute⟩

def componentDet (t : Normal C) (hs : RowType C s 0) (a : Central t) (n : ℕ) (z : ℂ) :=
  gradeDet (St.row t hs n) (decomposition t hs (projection t a) n).val (grade t hs n z)

theorem row_dot (t : Normal C) (n : ℕ) :
    (St.row t hs n).d = 1 ↔ C.d = (-1:ℂ)^n := by
  have he := (row_spec t hs n).dot.trans hs.eq_dot.symm
  rw [← he]
  constructor
  · intro h
    rw [h,one_mul]
  · intro h
    exact mul_right_cancel₀ (show (-1:ℂ)^n ≠ 0 by simp) (h.trans (one_mul _).symm)

theorem det_eq (a : Central t) (hz : z*z = 1) :
    componentDet t hs a n z = PolarOrbit.row C t.X a.val n z :=
  (row_character hs a n hz).symm

structure HomReading (p : Cover G C) (t : Normal C) (hs : RowType C s 0)
    (E : ILS) (η : G →* ℂ) (χ : G → ℂ) where
  support : Finset ℕ
  power : ℕ → ℂ → ℤ
  zero : ∀ n, n ∉ support → ∀ a, power n a = 0
  formula : ∀ i : G, ∀ hi : PolarOrbit.Central C t.X (p.rep i),
    χ i = η i * ∏ n ∈ support, (componentDet t hs (lift p i hi) n 1 ^ power n 1 *
      componentDet t hs (lift p i hi) n (-1) ^ power n (-1))
  marked : ∀ n a, (St.row t hs n).d = 1 → a = 1 ∨ a = -1 →
    (-1:ℂ)^power n a = signBit (cell E n a)

def fromMatrix (r : Reading p t.X E η χ) : HomReading p t hs E η χ where
  support := r.support
  power := r.power
  zero := r.zero
  formula i hi := by
    rw [r.formula i hi]
    congr 1
    apply Finset.prod_congr rfl
    intro n _
    rw [det_eq hs _ (one_mul _),det_eq hs _ (show (-1:ℂ)*(-1) = 1 by simp)]
    rfl
  marked n a h := r.marked n a ((row_dot hs t n).mp h)

def HomReading.matrix (r : HomReading p t hs E η χ) : Reading p t.X E η χ where
  support := r.support
  power := r.power
  zero := r.zero
  formula i hi := by
    rw [r.formula i hi]
    congr 1
    apply Finset.prod_congr rfl
    intro n _
    rw [det_eq hs _ (one_mul _),det_eq hs _ (show (-1:ℂ)*(-1) = 1 by simp)]
    rfl
  marked n a h := r.marked n a ((row_dot hs t n).mpr h)


def readingEquiv (t : Normal C) (hs : RowType C s 0) :
    Reading p t.X E η χ ≃ HomReading p t hs E η χ where
  toFun := fromMatrix hs
  invFun := HomReading.matrix hs
  left_inv _ := rfl
  right_inv _ := rfl

theorem actual_grade (a : Central t) (hd : (St.row t hs n).d = 1) :
    componentDet t hs a n z =
      gradeDet (St.row t hs n) (decomposition t hs (projection t a) n).val z := by
  rw [componentDet,grade_same hs hd]

theorem HomReading.normalized (r : HomReading p t hs E η χ) (i : G)
    (hi : PolarOrbit.Central C t.X (p.rep i)) :
    χ i / η i = ∏ n ∈ r.support, (componentDet t hs (lift p i hi) n 1 ^ r.power n 1 *
      componentDet t hs (lift p i hi) n (-1) ^ r.power n (-1)) := by
  rw [r.formula i hi,mul_div_cancel_left₀ _ (char_nonzero η i)]

end Levi

end BMSZ.Cayley
