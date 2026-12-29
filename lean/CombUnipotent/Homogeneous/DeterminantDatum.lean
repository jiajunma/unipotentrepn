import CombUnipotent.Homogeneous.FreeMarking
import CombUnipotent.Analysis.IntegralCycleTwist

/-! # Tensoring an admissible line with the two compact determinant characters -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}
  {O : OrbitRanks V xs} {b : Analysis.Kind} {η : G →* ℂ}
  [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s) (hb : Realizes C b)

open Orbit.MYD _root_.ILS Characters Graded.Levi

variable {x : Module.End ℂ V} (hd : C.d = 1) (he : C.ε = 1)
  (p q : ℕ)

/-- Product of the two determinant characters restricted to the matrix
stabilizer, before pullback to the cover. -/
def signFactor (C : ClassicalSpace V) (x : Module.End ℂ V) (p q : ℕ) :
    isotropy C x →* ℂ where
  toFun g := Characters.factor C g.val p q
  map_one' := by
    have h (a : ℂ) : gradeDet C 1 a = 1 := detOn_id (fun _ _ ↦ rfl)
    change Characters.factor C 1 p q = _
    rw [Characters.factor,h,h,one_pow,one_pow,one_mul]
  map_mul' g k := by
    change Characters.factor C (g.val * k.val) p q = _
    rw [Characters.factor,Characters.factor,Characters.factor,gradeDet,gradeDet,
      detOn_mul (stable g.prop.1 1) (stable k.prop.1 1),
      detOn_mul (stable g.prop.1 (-1)) (stable k.prop.1 (-1)),mul_pow,mul_pow]
    exact mul_mul_mul_comm _ _ _ _

theorem signFactor_polynomial :
    AlgebraicOn (signFactor C x p q) := by
  obtain ⟨a,ha⟩ := grade_polynomial C 1
  obtain ⟨b,hb⟩ := grade_polynomial C (-1)
  refine ⟨a^p * b^q,fun g ↦ ?_⟩
  rw [map_mul,map_pow,map_pow,ha _ g.prop.1,hb _ g.prop.1]
  rfl

include hd in
theorem signFactor_square (g : isotropy C x) :
    signFactor C x p q g ^ 2 = 1 := by
  change (gradeDet C g.val 1 ^ p * gradeDet C g.val (-1) ^ q) ^ 2 = 1
  rw [mul_pow,pow_right_comm,pow_right_comm (gradeDet C g.val (-1)),sq,sq,
    grade_square hd g.prop.1 (.inl rfl),grade_square hd g.prop.1 (.inr rfl),
    one_pow,one_pow,one_mul]

def twistDatum (hd : C.d = 1) (p q : ℕ) (e : Cycle.Datum s x) : Cycle.Datum s x :=
  (e.flip (signFactor_polynomial p q) (signFactor_square hd p q)).choose

theorem twistDatum_action (e : Cycle.Datum s x) {i : G} (hi : Central C x (s.rep i)) :
    (twistDatum hd p q e).action i = e.action i * Characters.character s p q i :=
  (e.flip (signFactor_polynomial p q) (signFactor_square hd p q)).choose_spec i hi

end BMSZ.Homogeneous
