import CombUnipotent.AC.BundleLayers

/-! # Additivity and independence with complex coefficients -/

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q} {xs : DualPart}
  {M : Type} [AddCommGroup M] [Module (Poly V) M] {v : G → M →+ M}

variable {U N : Type} [AddCommGroup U] [Module (Poly V) U] [AddCommGroup N] [Module (Poly V) N]
  {u : G → U →+ U} {w : G → N →+ N}
  [Module ℂ M] [IsScalarTower ℂ (Poly V) M] {d : Compatible s v}

theorem short [Module.Finite (Poly V) M] (hs : ClassicalCover s)
    (hr : Rational s (compactOp d)) (h : Mixed.OnSlice Q M)
    (hp : ∃ n, power M (output Q xs) n = ⊥)
    (e : Seq (S := Poly V) u v w) :
    let C := Mixed.classes s xs
    C.valid u ∧ C.valid w ∧ cycle hs xs v = cycle hs xs u + cycle hs xs w := by
  obtain ⟨hu,hw,he⟩ := Mixed.exact hr h hp e
  refine ⟨hu,hw,?_⟩
  exact (congrArg (extend hs xs) he).trans (map_add _ _ _)

theorem independent {X : Type} [AddCommGroup X] [Module ℂ X] {F F' : Layers V X}
    (hs : ClassicalCover s) (M : HC s X) (hF : Good F M.K) (hG : Good F' M.K)
    (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    (hb : ∀ u, F'.act u = M.D (HC.direction Q u))
    (hp : ∃ m, power F.Gr (output Q xs) m = ⊥) :
    (∃ n, power F'.Gr (output Q xs) n = ⊥) ∧
    (Mixed.classes s xs).valid hF.graded ∧ (Mixed.classes s xs).valid hG.graded ∧
    cycle hs xs hF.graded = cycle hs xs hG.graded := by
  obtain ⟨hq,hv,hw,eq⟩ := Mixed.independent M hF hG ha hb hp
  exact ⟨hq,hv,hw,congrArg (extend hs xs) eq⟩

end BMSZ.AC.Bundles
