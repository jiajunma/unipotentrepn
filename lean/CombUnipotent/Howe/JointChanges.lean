import CombUnipotent.Howe.JointNormal

/-!
# Strict and diagonal changes of an isotropic rectangular block

Use scalar equations on the entries of the linear part. For strict
directions, each new label is earlier in exactly one of the two
orders. The other coordinates of the oscillator can be arbitrary.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open Analysis.SectionTen.Moment Fock
open Complex (I)
variable {ι E : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E]
  {H : ClassicalSpace E}
variable (b : Darboux H ι)
variable {l : ℕ} (z : Fin l → Fin l → ι)

def Strict (A : ι → ι → ℂ) : Prop :=
  ∃ r c : Fin l → Fin l → ℂ,
    (∀ i j, j ≤ i → r i j = 0) ∧ (∀ i j, j ≤ i → c i j = 0) ∧
      ∀ i j t, A t (z i j) = (∑ a, if z a j = t then r a i else 0) +
        ∑ a, if z i a = t then c a j else 0

def Scales (A : ι → ι → ℂ) (a c : Fin l → ℂ) : Prop :=
  ∀ i j t, A t (z i j) = if z i j = t then a i + c j else 0

theorem field_letter (A : ι → ι → ℂ) (s : ι) :
    field A (X s) = ∑ t, A t s • (X t : Poly ι) := by
  refine sum_congr rfl fun t _ ↦ ?_
  rw [sum_eq_single s]
  · simp
  · intro j _ h
    rw [pderiv_X_of_ne h.symm,zero_mul,smul_zero]
  simp

theorem Strict.kill {z : Fin l → Fin l → ι} {A : ι → ι → ℂ}
    (h : Strict z A) {u : Fin l → ℕ} (hu : Antitone u) :
    field A (flag z u) = 0 := by
  obtain ⟨r,c,hr,hc,he⟩ := h
  refine flag_killed z u hu r c hr hc _ fun i j ↦ ?_
  rw [field_letter]
  simp only [he,add_smul,sum_add_distrib,sum_smul]
  apply congrArg₂ (· + ·)
  · rw [sum_comm]
    simp [ite_smul]
  rw [sum_comm]
  simp [ite_smul]

theorem Scales.weight {z : Fin l → Fin l → ι} {A : ι → ι → ℂ} {a c : Fin l → ℂ}
    (h : Scales z A a c) {u : Fin l → ℕ} (hu : Antitone u) :
    field A (flag z u) = (∑ i, (u i : ℂ) * (a i + c i)) • flag z u := by
  let R (a : Fin l → ℂ) (i j : Fin l) := if i = j then a j else 0
  have hr (a : Fin l → ℂ) (i j : Fin l) (hij : j < i) : R a i j = 0 := ite_eq_right hij.ne'
  have he (i j) : field A (X (z i j)) = (∑ s, R a s i • (X (z s j) : Poly ι)) +
      ∑ s, R c s j • X (z i s) := by
    rw [field_letter]
    simp [h i j,R,ite_smul,add_smul]
  simpa only [R,ite_true] using flag_weight z u hu _ _ (hr a) (hr c) A he

end BMSZ.Howe.JointTest
