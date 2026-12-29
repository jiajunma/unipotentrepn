import CombUnipotent.Howe.JointAdapted

/-!
# The ordered polarization in the corrected tensor form

The scale in the dual letters depends on the domain of the Hom
presentation. The two indices of each polynomial variable are
always the orthogonal coordinate and an increasing symplectic label.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
variable {V W E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {P : ClassicalSpace V} {Q : ClassicalSpace W}
  {H : ClassicalSpace E}
open BMSZ.Theory.Paper.JAMS
variable {m n : ℕ}
open Adaptation
namespace TensorChart

variable (t : TensorChart P Q H) (o : Orthogonal P m) (s : Symplectic Q n) (hn : Even n)

def normalizer := (2 * I * t.scale)⁻¹

theorem normalize (x : ℂ) : 2 * I * (t.normalizer * (t.scale * x)) = x := by
  unfold normalizer
  have h := t.ne
  field_simp

def phase : Darboux H (Fin m × Fin (n/2)) where
  e i := t.tensor (o.v i.1) (s.p i.2)
  f i := t.normalizer • t.tensor (o.w i.1) (s.q i.2)
  skew := t.skew
  ee i j := by rw [t.form,s.pp hn,mul_zero]
  ff i j := by
    rw [map_smul,map_smul,LinearMap.smul_apply,t.form,s.qq hn,mul_zero,smul_zero,smul_zero]
  fe i j := by
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,t.form,o.dual,s.qp hn,
      mul_assoc t.scale,t.normalize]
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all
  dim := by
    obtain ⟨k,hk⟩ := hn
    rw [t.dim,o.dim,s.dim,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      ← mul_assoc,mul_comm 2,mul_assoc,show 2 * (n/2) = n by omega]

theorem read_up (i : Fin m × Fin (n/2)) (x : V) (y : W) :
    up (t.phase o s hn) i (t.tensor x y) = P.B (o.w i.1) x * Q.B (s.q i.2) y := by
  change 2 * I * H.B (t.normalizer • t.tensor _ _) _ = _
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,t.form,mul_assoc t.scale,t.normalize]

theorem read_down (i : Fin m × Fin (n/2)) (x : V) (y : W) :
    down (t.phase o s hn) i (t.tensor x y) =
      -2 * I * (t.scale * P.B (o.v i.1) x * Q.B (s.p i.2) y) := by
  change -2 * I * H.B (t.tensor _ _) _ = _
  rw [t.form]

end TensorChart

end BMSZ.Howe.JointTest
