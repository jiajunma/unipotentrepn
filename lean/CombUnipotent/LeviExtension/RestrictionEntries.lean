import CombUnipotent.LeviExtension.RestrictionVacuum

/-! # All bilinear coordinates of the compact matrix -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct


open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

def pairCoord (s : Cover G Q) (i : V × V) (g : G) := Q.B (s.rep g i.1) i.2

theorem pair_matrix [FiniteDimensional ℂ V] (s : Cover G Q) (i : V × V) : MatrixMap s (pairCoord s i) :=
  (MatrixMap.matrix s).post ((Q.B.flip i.2).comp (LinearMap.applyₗ i.1))

theorem pair_separates (x y : G) (h : ∀ i, pairCoord s i x = pairCoord s i y) :
    s.rep x = s.rep y := by
  apply LinearEquiv.ext
  intro v
  apply sub_eq_zero.mp
  apply Q.nondegenerate.1
  intro w
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  exact h (v,w)

theorem pair_left (s : Cover G Q) (i : V × V) (k x : G) :
    pairCoord s i (k⁻¹*x) = pairCoord s (i.1,s.rep k i.2) x := by
  rw [pairCoord,pairCoord,← (s.compact k).1 _ _]
  change Q.B ((s.rep k * s.rep (k⁻¹*x)) i.1) (s.rep k i.2) = _
  rw [← map_mul,mul_inv_cancel_left]

theorem pair_star (s : Cover G Q) (i : V × V) (k : s.realCompact) :
    star (pairCoord s i k.val) = pairCoord s (Q.J i.1,Q.J i.2) k.val := by
  have h : ∀ x, Q.J (s.rep k.val x) = s.rep k.val (Q.J x) := k.prop.1.2
  change star (Q.B (s.rep k.val i.1) i.2) = Q.B (s.rep k.val (Q.J i.1)) (Q.J i.2)
  rw [← h,Q.B_J]
  rfl

variable [FiniteDimensional ℂ V] [TopologicalSpace s.realCompact]
  (hc : CompactCoordinates s)

def compactPair (i : V × V) : C(s.realCompact,ℂ) :=
  ⟨_,on_compact hc (pair_matrix s i)⟩

def separating : V × V ⊕ Bool → C(s.realCompact,ℂ) :=
  Sum.elim (compactPair hc) (fun b ↦ if b then compactVac hc else star (compactVac hc))

end BMSZ.Theory.LeviExtension.CompactBase
