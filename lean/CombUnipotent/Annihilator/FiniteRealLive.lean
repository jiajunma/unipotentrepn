import CombUnipotent.Annihilator.FiniteLive
import CombUnipotent.Annihilator.AnnihilatorDimension
import CombUnipotent.Annihilator.DufloAbelian

/-! # Surviving representatives of annihilators for actual real pairs
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall BMSZ.Theory
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)
  {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F} {X : HCModule S}
  (c : Central R) (Q : R.Lattice) (lam : B.Weight) (q : Q.Q)

/-- The primitive witness for a simple real pair can differ from its
underlying module over the enveloping algebra. -/
theorem finite_real_live (hd : R.DominantWeight (lam + q.val)) (hs : X.Simple)
    (hc : Generalized (c.χ (lam + q.val)) X.M) [FiniteDimensional ℂ X.M.V] :
    ∃ w : R.weyl, Disjoint (R.descents lam w) (Q.wall lam q : Set _) ∧
      Z.ideal (lam + q.val) w = X.M.ann :=
  Z.finite_live c Q lam q hd (HCModule.primitive hs hc) (ann_quotient_finite X.M)

theorem abelian_real_live (hd : R.DominantWeight (lam + q.val)) (hs : X.Simple)
    (hc : Generalized (c.χ (lam + q.val)) X.M) (h : ∀ x y : D.L, ⁅x, y⁆ = 0) :
    ∃ w : R.weyl, Disjoint (R.descents lam w) (Q.wall lam q : Set _) ∧
      Z.ideal (lam + q.val) w = X.M.ann :=
  (Z.live_orbit_iff Q lam q hd X.M.ann).mp
    (Z.duflo_abelian h c _ _ (HCModule.primitive hs hc))

end BMSZ.Counting.Continuation.AV.Standards
