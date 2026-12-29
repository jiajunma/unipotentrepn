import CombUnipotent.Howe.Quotients
import CombUnipotent.Theory.GoodCoinvariantScoped

/-!
# Howe duality for the tower of Hausdorff quotients

The atlas must separate isomorphism classes. For a fixed input the
surjections in Corresponds are already open. Only source recovery needs
strictness. Multiplicity applies to all continuous maps on a full lift.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant
open Analysis (Kind CompletedTensor pureTensor)
open DualPart Orbit Counting Counting.BlockSigns Construction GoodTower

/-- Retain openness as well as equivariance in the product projection. -/
theorem open_product {G H : Type} [Group G] [Group H] {F : Action (G × H)} {Z : Action G}
    (h : F.Coinvariants Z) :
    ∃ q : F.V →L[ℂ] Z.V, Function.Surjective q ∧ IsOpenMap q ∧
      ∀ g k v, q (F.act (g,k) v) = Z.act g (q v) := by
  obtain ⟨q, hq, ho, he, hg⟩ := h
  refine ⟨q, hq, ho, ?_⟩
  intro g k v
  have hr : F.act (1,k) v - v ∈ q.toLinearMap.ker := by
    rw [he]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, v, rfl⟩)
  have hh : q (F.act (1,k) v) = q v := sub_eq_zero.mp ((map_sub q _ _).symm.trans hr)
  rw [show (g,k) = (g,1)*(1,k) by simp, map_mul]
  exact (hg _ _).trans (congrArg (Z.act _) hh)

namespace Pair
variable {P : Pair} {X : Action P.source.G} {Y Z : Action P.target.G}

theorem open_joint_of_quotient (a : (diagonal X P.W).Coinvariants Z)
    (h : Z.Quotient Y) : Nonempty (P.OpenJoint X Y) := by
  obtain ⟨q, hq, ho, hg⟩ := open_product a
  obtain ⟨u, hu, hs, h₀⟩ := h
  refine ⟨⟨u.comp q, hs.comp hq, h₀.comp ho, ?_⟩⟩
  intro g k x w
  change u (q _) = Y.act g (u (q (pureTensor x w)))
  rw [← GoodTower.pure X P.W g k x w, hg, hu]

theorem DegreeSpaces.atMostOne (D : P.DegreeSpaces) (a : (diagonal X P.W).Coinvariants Z)
    (hx : X ∈ P.source.cw) (sx : X.Simple) (hy : Y ∈ P.target.cw) (sy : Y.Simple) :
    Z.AtMostOne Y := by
  intro u v hu hv hn
  let q := projection (P := P) (X := X) a
  obtain ⟨c, hc⟩ := D.multiplicity hx sx hy sy (q.restrict u hu)
    (q.restrict v hv) (q.nonzero u hu hn)
  have he : v.comp q.q = c • u.comp q.q := CompletedTensor.ext _ _ hc
  refine ⟨c, fun z ↦ ?_⟩
  obtain ⟨w, rfl⟩ := q.onto z
  exact DFunLike.congr_fun he w

end Pair

namespace Models
variable {M : Models} (k : M.Stable) {s : Kind} {z w : Signs} {x y : M.A}

theorem open_occurrence (h : (M.tower k).Corresponds s z w x y) :
    Nonempty ((M.dualPair s z w).OpenJoint (M.rep s.dual w x) (M.rep s z y)) :=
  Pair.open_joint_of_quotient ((M.tower k).coinvariants h.1 h.2.1.1) h.2.2.2

theorem recover_target (D : (M.dualPair s z w).DegreeSpaces)
    {v} (h : (M.tower k).Corresponds s z w x y) (g : (M.tower k).Corresponds s z w x v) :
    y = v := by
  obtain ⟨f⟩ := open_occurrence k h
  obtain ⟨a⟩ := open_occurrence k g
  obtain ⟨e, he, _⟩ := f.compare D a
    ((M.atlas s.dual w).member x h.2.1.1) h.2.1.2
    ((M.atlas s z).member y h.2.2.1.1) h.2.2.1.2
    ((M.atlas s z).member v g.2.2.1.1) g.2.2.1.2
  exact (M.atlas s z).separate y h.2.2.1.1 v g.2.2.1.1 ⟨matchOfEquiv e he⟩

theorem recover_source (D : (M.dualPair s z w).DegreeSpaces)
    (t : (M.dualPair s z w).source.StrictProjections) {u}
    (h : (M.tower k).Corresponds s z w x y) (g : (M.tower k).Corresponds s z w u y) :
    x = u := by
  obtain ⟨hx, sx, hy, sy, b, hb⟩ := Registered.related k h
  obtain ⟨hu, su, _, _, a, ha⟩ := Registered.related k g
  obtain ⟨R⟩ := b.source_relation D a hx hu hy sy hb ha
  obtain ⟨e, he⟩ := R.isomorphic t hx hu sx su
  exact (M.atlas s.dual w).separate x h.2.1.1 u g.2.1.1 ⟨matchOfEquiv e he⟩

variable (D : ∀ s z w, M.pair s z w → (M.dualPair s z w).DegreeSpaces)
include D

theorem duality_of_degrees
    (t : ∀ s z w, M.pair s z w → (M.dualPair s z w).source.StrictProjections) :
    (M.tower k).HoweDuality where
  target h g := recover_target k (D _ _ _ h.1) h g
  source h g := recover_source k (D _ _ _ h.1) (t _ _ _ h.1) h g

theorem multiplicity_of_degrees : (M.tower k).HoweMultiplicity := by
  intro s z w x y h hx hy
  exact (D s z w h).atMostOne ((M.tower k).coinvariants h hx.1)
    ((M.atlas s.dual w).member x hx.1) hx.2 ((M.atlas s z).member y hy.1) hy.2

end Models
end BMSZ.Theory.GoodCoinvariant
