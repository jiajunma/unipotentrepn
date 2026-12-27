import CombUnipotent.Theory.InducedUnitaryHilbert
import CombUnipotent.Analysis.TensorQuotientSpace

/-! # The smooth external tensor product and the diagonal sign in the Levi -/

noncomputable section

namespace BMSZ.Theory.InducedUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open Analysis

variable {G H : Type} [Group G] [Group H]

def tensorOperators (X : Action G) (Y : Action H) :
    G × H →* (CompletedTensor X.V Y.V →L[ℂ] CompletedTensor X.V Y.V) where
  toFun g := CompletedTensor.map (operators X g.1) (operators Y g.2)
  map_one' := by
    rw [Prod.fst_one,Prod.snd_one,map_one,map_one]
    exact CompletedTensor.map_id
  map_mul' g h := by
    rw [Prod.fst_mul,Prod.snd_mul,map_mul,map_mul]
    exact CompletedTensor.map_comp (operators X g.1) (operators Y g.2)
      (operators X h.1) (operators Y h.2)

/-- External tensor product on the separated completion for the projective topology. -/
def tensor (X : Action G) (Y : Action H) : Action (G × H) where
  V := CompletedTensor X.V Y.V
  tsmul := by
    have : PolynormableSpace ℂ (CompletedTensor X.V Y.V) := CompletedTensor.polynormable
    exact (PolynormableSpace.withSeminorms ℂ _).continuousSMul
  act := {
    toFun := fun g ↦ (tensorOperators X Y g).toLinearMap
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g h ↦ by rw [map_mul]; rfl }
  cont g := (tensorOperators X Y g).continuous

variable {X : Action G} {Y : Action H}

theorem tensor_pure (g : G × H) (x : X.V) (y : Y.V) :
    (tensor X Y).act g (pureTensor x y) = pureTensor (X.act g.1 x) (Y.act g.2 y) :=
  CompletedTensor.map_pure (operators X g.1) (operators Y g.2) x y

theorem tensor_scalar (g : G × H) (a b : ℂ)
    (hx : ∀ x, X.act g.1 x = a • x) (hy : ∀ y, Y.act g.2 y = b • y)
    (v : (tensor X Y).V) :
    (tensor X Y).act g v = (a*b) • v := by
  refine CompletedTensor.induct
    (P := fun u ↦ (tensor X Y).act g u = (a*b) • u) v
    (isClosed_eq ((tensor X Y).cont g) (continuous_const_smul (a*b))) ?_ ?_
  · intro x y
    rw [tensor_pure,hx,hy]
    change CompletedTensor.pure (a • x) (b • y) = (a*b) • CompletedTensor.pure x y
    rw [map_smul CompletedTensor.pure,LinearMap.smul_apply,map_smul,smul_smul]
  · intro u v hu hv
    exact (map_add ((tensor X Y).act g) u v).trans
      ((congrArg₂ (· + ·) hu hv).trans (smul_add (a*b) u v).symm)

/-- For two genuine factors the simultaneous central involution acts trivially. -/
theorem tensor_sign (g : G × H) (hx : ∀ x, X.act g.1 x = -x) (hy : ∀ y, Y.act g.2 y = -y) :
    (tensor X Y).act g = 1 := by
  apply LinearMap.ext
  intro v
  simpa using tensor_scalar g (-1) (-1) (X := X) (Y := Y)
    (by simpa using hx) (by simpa using hy) v

theorem tensor_sign_kernel {N : Subgroup (G × H)} (z : G × H)
    (hN : ∀ h ∈ N, h = 1 ∨ h = z)
    (hx : ∀ x, X.act z.1 x = -x) (hy : ∀ y, Y.act z.2 y = -y) :
    N ≤ (tensor X Y).act.ker := by
  intro h hh
  rcases hN h hh with rfl|rfl
  · exact map_one _
  · exact tensor_sign _ hx hy

/-- A representation killing N descends to the quotient with the original topology. -/
def descend (X : Action G) (N : Subgroup G) [N.Normal] (hn : N ≤ X.act.ker) :
    Action (G ⧸ N) where
  V := X.V
  act := QuotientGroup.lift N X.act hn
  cont q := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    exact X.cont g

variable {N : Subgroup G} [N.Normal] (hn : N ≤ X.act.ker)

theorem descend_apply (g : G) (x : X.V) : (descend X N hn).act g x = X.act g x := rfl

theorem descend_unitarizable :
    UnitaryLift.Unitarizable (descend X N hn) ↔ UnitaryLift.Unitarizable X := by
  constructor
  · rintro ⟨A,hc,hp,hu⟩
    exact ⟨A,hc,hp,fun g ↦ hu g⟩
  · rintro ⟨A,hc,hp,hu⟩
    refine ⟨A,hc,hp,?_⟩
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    exact hu g

theorem descend_simple : (descend X N hn).Simple ↔ X.Simple := by
  constructor
  · rintro ⟨h,hs⟩
    refine ⟨h,fun W hc hw ↦ hs W hc ?_⟩
    intro q
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    exact hw g
  · rintro ⟨h,hs⟩
    exact ⟨h,fun W hc hw ↦ hs W hc (fun g ↦ hw g)⟩

end BMSZ.Theory.InducedUnitary
