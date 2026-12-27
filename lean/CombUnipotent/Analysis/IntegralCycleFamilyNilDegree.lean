import CombUnipotent.Analysis.IntegralCycleFamilyLower

/-! # Degree growth for the actual graded module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace NilSupport

variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {F : Layers V E} {x y : F.Gr} {n : ℕ}

/-- Vanishing of the first slots of a representative of a graded vector. -/
def High (F : Layers V E) (n : ℕ) (x : F.Gr) : Prop :=
  ∃ z : F.sections, F.lower.mkQ z = x ∧ ∀ i ≤ n, z.val i = 0

theorem high_zero (x : F.Gr) : High F 0 x := by
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  exact ⟨z,rfl,fun i hi ↦ (Nat.eq_zero_of_le_zero hi) ▸ F.degree_zero z⟩

theorem High.add (hx : High F n x) (hy : High F n y) : High F n (x+y) := by
  obtain ⟨z,rfl,hz⟩ := hx
  obtain ⟨w,rfl,hw⟩ := hy
  exact ⟨z+w,map_add _ _ _,fun i hi ↦ by
    change z.val i + w.val i = 0
    rw [hz i hi,hw i hi,add_zero]⟩

theorem High.smul (hx : High F n x) (c : ℂ) : High F n (c • x) := by
  obtain ⟨z,rfl,hz⟩ := hx
  exact ⟨c • z,map_smul _ _ _,fun i hi ↦ by
    change c • z.val i = 0
    rw [hz i hi,smul_zero]⟩

theorem High.shift (hx : High F n x) (a : Coordinate V) :
    High F (n+1) (MvPolynomial.X (R := ℂ) a • x) := by
  obtain ⟨z,rfl,hz⟩ := hx
  rw [F.X_smul,F.symbol_mk]
  refine ⟨_,rfl,?_⟩
  rintro (_|i) hi
  · rfl
  change F.act a (z.val i) = 0
  rw [hz i (Nat.le_of_succ_le_succ hi),map_zero]

theorem High.positive (hx : High F n x) (p : Poly V) :
    High F (n+1) ((p - MvPolynomial.C (ev 0 p)) • x) := by
  induction p using MvPolynomial.induction_on generalizing n x with
  | C c =>
    simp only [ev,MvPolynomial.eval_C,sub_self,zero_smul]
    exact ⟨0,map_zero _,fun _ _ ↦ rfl⟩
  | add p q hp hq =>
    rw [map_add,map_add,add_sub_add_comm,add_smul]
    exact (hp hx).add (hq hx)
  | mul_X p a hp =>
    have hz : ev 0 (MvPolynomial.X (R := ℂ) a) = 0 := by
      simp [ev]
    rw [map_mul,hz,mul_zero,map_zero,sub_zero,mul_smul]
    have ht := hx.shift a
    have hu := hp ht
    obtain ⟨z,he,hz⟩ := hu
    have hm : High F (n+1) ((p - MvPolynomial.C (ev 0 p)) •
        (MvPolynomial.X (R := ℂ) a • x)) :=
      ⟨z,he,fun i hi ↦ hz i (Nat.le_succ_of_le hi)⟩
    have hc := ht.smul (ev 0 p)
    rw [sub_smul,← MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_smul] at hm
    simpa only [sub_add_cancel] using hm.add hc

/-- A polynomial vanishing at the origin raises the grading by at
least one at each multiplication. -/
theorem high_power (x : F.Gr) {p : Poly V} (h : ev 0 p = 0) (n : ℕ) :
    High F n (p ^ n • x) := by
  induction n with
  | zero =>
    rw [pow_zero,one_smul]
    exact high_zero x
  | succ n ih =>
    rw [pow_succ',mul_smul]
    simpa only [h,map_zero,sub_zero] using ih.positive p

end NilSupport

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
