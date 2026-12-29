import CombUnipotent.Howe.JointTriangular
import CombUnipotent.Howe.CenterFunctional

/-!
# One normalized polynomial coefficient for both actions

Use the Fischer functional on the common highest vector. Its
restriction to either algebra uses the same value on every mixed
operator, without choosing an extension from either side.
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
open BMSZ.Theory.GoodOscillator BMSZ.Howe.CenterTransfer

def coefficient (p : Poly ι) : Dual ℂ (Module.End ℂ (Poly ι)) where
  toFun T := pairing (T p) p / pairing p p
  map_add' A B := by rw [LinearMap.add_apply,add_left,add_div]
  map_smul' c A := by rw [LinearMap.smul_apply,smul_left,RingHom.id_apply,smul_eq_mul,mul_div_assoc]

theorem coefficient_one {p : Poly ι} (hp : p ≠ 0) : coefficient p 1 = 1 :=
  div_self (nonzero hp)

variable {B : Type} [Ring B] [Algebra ℂ B] {g : Submodule ℂ B} {n : ℕ}
  (T : Triangle g n) (μ : List ℂ) (w : B →ₐ[ℂ] Module.End ℂ (Poly ι))

theorem highest_of_vector (p : Poly ι) (hp : p ≠ 0)
    (ha : ∀ x : T.upper, w x.val p = 0)
    (hb : ∀ x : T.lower, ∀ q, pairing (w x.val q) p = 0)
    (ht : ∀ x : T.torus, w x.val p = (T.weight μ x - T.rho x) • p) :
    Highest T μ ((coefficient p).comp w.toLinearMap) := by
  constructor
  · change coefficient p (w 1) = _
    rw [map_one,coefficient_one hp]
  · intro a x
    change coefficient p (w _) = 0
    rw [map_mul]
    change pairing (w x (w a.val p)) p / _ = _
    rw [ha a,map_zero,zero_left,zero_div]
  · intro a x
    change coefficient p (w _) = 0
    rw [map_mul]
    change pairing (w a.val (w x p)) p / _ = _
    rw [hb a,zero_div]
  intro a x
  change coefficient p (w _) = _ * coefficient p (w x)
  rw [map_mul]
  change pairing (w x (w a.val p)) p / pairing p p =
    _ * (pairing (w x p) p / pairing p p)
  rw [ht a,map_smul,smul_left,mul_div_assoc]

end BMSZ.Howe.JointTest
