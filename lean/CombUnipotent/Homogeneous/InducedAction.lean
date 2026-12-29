import CombUnipotent.Homogeneous.OrbitChart

/-! # The set-theoretic action of an associated bundle -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {G : Type} [Group G] {U : Subgroup G} {B : CoordAlg ℂ G}
  {C : CoordAlg ℂ (G ⧸ U)} {n m k : ℕ}

/-- Representatives are used only to label individual fibres. -/
def representative (y : G ⧸ U) : G :=
  if y = origin U then 1 else Quotient.out y

theorem rep_origin (U : Subgroup G) : representative (origin U) = 1 := by simp [representative]

theorem coset_rep (y : G ⧸ U) : QuotientGroup.mk (representative y) = y := by
  by_cases h : y = origin U
  · rw [h,rep_origin]; rfl
  rw [representative,ite_eq_right h]
  exact Quotient.out_eq _

/-- The stabilizer element comparing two choices of representative. -/
def factor (g : G) (y : G ⧸ U) : U :=
  ⟨(representative (g • y))⁻¹ * (g * representative y), QuotientGroup.eq.mp
    (by rw [coset_rep,← coset_smul,coset_rep])⟩

theorem factor_one (y : G ⧸ U) : factor 1 y = 1 := by
  apply Subtype.ext
  simp [factor]

theorem factor_mul (g h : G) (y : G ⧸ U) :
    factor (g*h) y = factor g (h • y) * factor h y := by
  apply Subtype.ext
  simp [factor,mul_smul,mul_assoc]

theorem factor_origin (u : U) : factor u.val (origin U) = u := by
  apply Subtype.ext
  simp [factor,stabilizer_fixes,rep_origin]

variable (ρ : U →* Module.End ℂ (Vec n))

def inducedAction : FibreAction U n where
  act g y := ρ (factor g y)
  one y v := by rw [factor_one,map_one]; rfl
  mul g h y v := by rw [factor_mul,map_mul]; rfl

theorem induced_origin (u : U) : (inducedAction ρ).act u.val (origin U) = ρ u := by
  change ρ (factor u.val (origin U)) = _
  rw [factor_origin]

theorem induced_product (x : G) (u : U) (v : Vec n) :
    (inducedAction ρ).act (x*u.val) (origin U) v = (inducedAction ρ).act x (origin U) (ρ u v) := by
  rw [FibreAction.mul,stabilizer_fixes,induced_origin]

end BMSZ.Homogeneous
