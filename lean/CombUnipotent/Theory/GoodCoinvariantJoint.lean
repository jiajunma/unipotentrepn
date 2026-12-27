import CombUnipotent.Theory.GoodCoinvariantQuotient
import CombUnipotent.Theory.GoodTowerTensor

/-! # Continuous bilinear maps obtained from maps on full lifts -/

noncomputable section

namespace BMSZ.Theory.GoodCoinvariant
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower

open Analysis (CompletedTensor pureTensor continuous_pureTensor)

/-- The kernel of an open projection to the full lift annihilates every
group difference. The residual action is therefore equivariant on
the entire product group. -/
theorem product {G H : Type} [Group G] [Group H] {F : Action (G × H)} {Z : Action G}
    (h : F.Coinvariants Z) :
    ∃ q : F.V →L[ℂ] Z.V, Function.Surjective q ∧
      ∀ g k v, q (F.act (g,k) v) = Z.act g (q v) := by
  obtain ⟨q,hq,_,he,hg⟩ := h
  refine ⟨q,hq,?_⟩
  intro g k v
  have hr : F.act (1,k) v - v ∈ q.toLinearMap.ker := by
    rw [he]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k,v,rfl⟩)
  have hh : q (F.act (1,k) v) = q v := sub_eq_zero.mp ((map_sub q _ _).symm.trans hr)
  rw [show (g,k) = (g,1)*(1,k) by simp,map_mul]
  exact (hg _ _).trans (congrArg (Z.act _) hh)

namespace Pair
variable {P : Pair} {X : Action P.source.G} {Y Z : Action P.target.G}

/-- The only properties needed from the quotient for the two
directions of duality and for multiplicity. -/
structure Projection (P : Pair) (X : Action P.source.G) (Z : Action P.target.G) where
  q : CompletedTensor X.V P.W.V →L[ℂ] Z.V
  onto : Function.Surjective q
  equivariant : ∀ g h x w, q (pureTensor (X.act h x) (P.W.act (g,h) w)) =
    Z.act g (q (pureTensor x w))

def projection (h : (diagonal X P.W).Coinvariants Z) : P.Projection X Z := by
  let q := product h
  refine ⟨q.choose,q.choose_spec.1,?_⟩
  intro g k x w
  exact (congrArg q.choose (GoodTower.pure X P.W g k x w).symm).trans
    (q.choose_spec.2 g k (pureTensor x w))

namespace Projection
variable (q : P.Projection X Z) (f : Z.V →L[ℂ] Y.V) (hf : Z.Intertwines Y f)

def restrict : P.Joint X Y where
  B := CompletedTensor.pure.compr₂ (f.comp q.q).toLinearMap
  continuous := (f.comp q.q).continuous.comp continuous_pureTensor
  equivariant g h x w := by
    change f (q.q (pureTensor _ _)) = Y.act g (f (q.q (pureTensor x w)))
    rw [q.equivariant,hf]

theorem nonzero (h : ∃ z, f z ≠ 0) : ∃ x w, (q.restrict f hf).B x w ≠ 0 := by
  by_contra! hz
  have e : f.comp q.q = 0 := CompletedTensor.ext _ _ hz
  obtain ⟨z,hz⟩ := h
  obtain ⟨v,rfl⟩ := q.onto z
  exact hz (DFunLike.congr_fun e v)

include q in
theorem related (hx : X ∈ P.source.cw) (sx : X.Simple)
    (hy : Y ∈ P.target.cw) (sy : Y.Simple) (h : Z.Quotient Y) : P.Related X Y := by
  obtain ⟨u,hu,hq,_⟩ := h
  have := sy.1
  obtain ⟨y,hy₀⟩ := exists_ne (0 : Y.V)
  obtain ⟨z,rfl⟩ := hq y
  exact ⟨hx,sx,hy,sy,q.restrict u hu,q.nonzero u hu ⟨z,hy₀⟩⟩

include q in
theorem multiplicity (k : P.Howe) (hx : X ∈ P.source.cw) (sx : X.Simple)
    (hy : Y ∈ P.target.cw) (sy : Y.Simple) : Z.AtMostOne Y := by
  intro u v hu hv hn
  obtain ⟨c,hc⟩ := k.multiplicity hx sx hy sy (q.restrict u hu) (q.restrict v hv)
    (q.nonzero u hu hn)
  have he : v.comp q.q = c • u.comp q.q := CompletedTensor.ext _ _ hc
  refine ⟨c,fun z ↦ ?_⟩
  obtain ⟨w,rfl⟩ := q.onto z
  exact DFunLike.congr_fun he w

end Projection
end Pair

end BMSZ.Theory.GoodCoinvariant
