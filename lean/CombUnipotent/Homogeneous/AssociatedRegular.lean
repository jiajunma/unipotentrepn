import CombUnipotent.Homogeneous.AssociatedChart

/-! # Joint regularity of the action in the associated bundle charts -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {G : Type} [Group G] {U : Subgroup G} {B : CoordAlg ℂ G}
  {C : CoordAlg ℂ (G ⧸ U)} {n m k : ℕ}

variable {ι : Type} {r : G → ι → ℂ} {ρ : U →* Module.End ℂ (Vec n)}

namespace OpenBasis
variable (b : ∀ y, OpenBasis B C ρ y)

theorem action_formula (y z : G ⧸ U) (g x : G) (hy : (b y).cut.val x ≠ 0)
    (hz : (b z).cut.val (g*x : G) ≠ 0) (v : Vec n) :
    (inducedAction ρ).inCharts (fun w ↦ (b w).chart) y z (g,x) v =
      (b z).inverse (g*x) ((b y).value x v) := by
  change ((b z).chart (g • (x : G ⧸ U))).symm
    ((inducedAction ρ).act g x ((b y).chart x v)) = _
  rw [coset_smul,(b y).chart_apply hy]
  have h := (inducedAction ρ).mul g x (origin U) ((b y).value x v)
  rw [origin_smul] at h
  rw [← h,(b z).chart_inverse hz]

theorem action_regular (q : QuotientCoords U C B) (y z : G ⧸ U) (g : G) (t : G ⧸ U)
    (hy : (b y).cut.val t ≠ 0) (hz : (b z).cut.val (g • t) ≠ 0) :
    RegFamily (productRing B C) ((inducedAction ρ).inCharts (fun w ↦ (b w).chart) y z) (g,t) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective t
  rw [coset_smul] at hz
  apply (joint_family q q.group _ g x).mpr
  have hv := RegFamily.pull (y := (g,x)) ((b y).value_regular x) (RegularPull.snd B B)
  have hi := RegFamily.pull (y := (g,x)) ((b z).inv_regular hz) q.group.mul
  have hu := orbit_projection q
  let a : productRing B B := ⟨_,(hu.comp (RegularPull.snd B B)) (b y).cut.property⟩
  let c : productRing B B := ⟨_,(hu.comp q.group.mul) (b z).cut.property⟩
  refine (hi.comp hv).congr (a*c) (mul_ne_zero hy hz) ?_
  rintro ⟨k,r⟩ hr v
  exact (action_formula b y z k r (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr) v).symm

def atlas (q : QuotientCoords U C B) : FibreAtlas B C (inducedAction ρ) where
  cut y := (b y).cut
  center y := (b y).center
  frame y := (b y).chart
  regular := action_regular b q

end OpenBasis

end BMSZ.Homogeneous
