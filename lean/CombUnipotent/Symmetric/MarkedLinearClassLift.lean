import CombUnipotent.Symmetric.MarkedChartLinear
import CombUnipotent.Symmetric.MarkedClassConjugacyTriple
import CombUnipotent.Symmetric.MarkedLinearCross

/-! # Recovering ordered linear class families and their tensor rules -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting BMSZ.Counting.Symmetric BMSZ.Counting.Symmetric.Marked
open BMSZ.Counting.Symmetric.Marked.Cartan BMSZ.Counting.Symmetric.Marked.FiniteIrrep
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Frame
open BMSZ.Counting.Standard BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.UnitaryFock Covariant Covariant.Signature
open BMSZ.Counting.Roots

theorem linear_parameter_comm {n : ℕ} {q : Bool} {W : Type} [AddCommGroup W] [Module ℂ W]
    {X : LinearData q W} {w : Fin n → ℤ} (P : LinearParameter X (q = true) w) :
    IsMulCommutative P.triple.H := by
  exact P.frame.linearEquiv.isMulCommutative.mp inferInstance

theorem linear_parameter_line {n : ℕ} {q : Bool} {W : Type} [AddCommGroup W] [Module ℂ W]
    {X : LinearData q W} {w : Fin n → ℤ} (P : LinearParameter X (q = true) w) (ν : Fin n → ℤ) :
    ((linearClassEquiv P.frame P.family.1 w).symm P.family.2).val ν = (FiniteIrrep.line (P.triple.χ ν)).classOf := by
  exact linearClassEquiv_symm P.frame P.family.1 w P.family.2 ν

theorem linear_parameter_recover {n : ℕ} {q : Bool} {W : Type} [AddCommGroup W] [Module ℂ W]
    {X : LinearData q W} {w : Fin n → ℤ} {x : Marked n} {B : Basis (Fin n) ℂ W}
    (u : x.LinearFrame X B) (a : S n) (Γ : linearClassFamilies u a w) (ν : Fin n → ℤ) :
    Γ.val ν = (FiniteIrrep.line (((linearClassEquiv u a w Γ).atWeight (arrange a ν)).comp u.linearEquiv.symm.toMonoidHom)).classOf := by
  have h := linearClassEquiv_symm u a w (linearClassEquiv u a w Γ) ν
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem linear_parameter_lines_conjugate {n : ℕ} {q : Bool} {W : Type} [AddCommGroup W]
    [Module ℂ W] {X : LinearData q W} {w : Fin n → ℤ} (P Q : LinearParameter X (q = true) w)
    (hP : IsMulCommutative P.triple.H) (hQ : IsMulCommutative Q.triple.H) :
    (ClassTriple.ofLine P.triple hP).Conjugate (ClassTriple.ofLine Q.triple hQ) ↔ P.tag = Q.tag := by
  rw [class_conjugate_iff, ClassTriple.scalar_ofLine, ClassTriple.scalar_ofLine, LinearParameter.conjugate_iff]

theorem linear_parameter_image {n : ℕ} {q : Bool} {W : Type} [AddCommGroup W] [Module ℂ W]
    {X : LinearData q W} {w : Fin n → ℤ} {p : ℕ} [FiniteDimensional ℂ W] (hn : finrank ℂ W = n)
    (hw : Coset p w) {T : Type 1} (u : T → LinearParameter X (q = true) w)
    (hu : Function.Surjective u) (x : Marked n) :
    (∃ t, (u t).tag = x) ↔ linearRange q x := by
  rw [← LinearParameter.range_iff X (q = true) hn hw x]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨u t, ht⟩
  · rintro ⟨P, hP⟩
    obtain ⟨t, rfl⟩ := hu P
    exact ⟨t, hP⟩

theorem linear_parameter_cross_one {n : ℕ} {q : Bool} {W : Type} [AddCommGroup W] [Module ℂ W]
    {X : LinearData q W} {w : Fin n → ℤ} {p : ℕ} (hw : Coset p w)
    (P : LinearParameter X (q = true) w) :
    LinearParameter.cross hw 1 P = P := by
  rcases P with ⟨x, B, h, u⟩
  letI := x.ordinaryAction false (fun _ _ ↦ q = true) hw
  exact congrArg (fun v ↦ (⟨x, B, h, v⟩ : LinearParameter X (q = true) w)) (one_smul (S n) u)

theorem linear_parameter_cross_mul {n : ℕ} {q : Bool} {W : Type} [AddCommGroup W] [Module ℂ W]
    {X : LinearData q W} {w : Fin n → ℤ} {p : ℕ} (hw : Coset p w) (k l : S n)
    (P : LinearParameter X (q = true) w) :
    LinearParameter.cross hw (k * l) P = LinearParameter.cross hw k (LinearParameter.cross hw l P) := by
  rcases P with ⟨x, B, h, u⟩
  letI := x.ordinaryAction false (fun _ _ ↦ q = true) hw
  exact congrArg (fun v ↦ (⟨x, B, h, v⟩ : LinearParameter X (q = true) w)) (mul_smul k l u)

end BMSZ.Counting.Symmetric.Marked.Cartan
