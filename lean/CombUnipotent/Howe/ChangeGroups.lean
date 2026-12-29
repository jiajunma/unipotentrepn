import CombUnipotent.Theory.GoodCoinvariantHowe
import CombUnipotent.Theory.ActionPullback
import CombUnipotent.Analysis.TensorCongr

/-!
# Changing group coordinates and the oscillator model

The equivalences on the two groups need only be algebraic. The
coefficient spaces keep their given topologies. The oscillator
comparison is a continuous linear equivalence in both directions.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant
open Langlands (pull)
open Analysis (CompletedTensor pureTensor)

section Group

variable {G H K U : Type} [Group G] [Group H] [Group K] [Group U]
  (i : G ≃* H) (j : K ≃* U)

theorem simple_pull {X : Action H} (h : X.Simple) : (pull i.toMonoidHom X).Simple := by
  refine ⟨h.1,fun L hc hs ↦ h.2 L hc ?_⟩
  intro g x hx
  obtain ⟨g,rfl⟩ := i.surjective g
  exact hs g x hx

theorem reflect_iso {X Y : Action H}
    (h : Isomorphic (pull i.toMonoidHom X) (pull i.toMonoidHom Y)) : Isomorphic X Y := by
  obtain ⟨e,he⟩ := h
  refine ⟨e, fun g x ↦ ?_⟩
  obtain ⟨g,rfl⟩ := i.surjective g
  exact he g x

theorem relations_pull (F : Action (H × U)) :
    (pull (i.prodCongr j).toMonoidHom F).relations = F.relations := by
  have h : {v : F.V | ∃ (g : K) (w : F.V), v = F.act (i 1,j g) w - w} =
      {v : F.V | ∃ (g : U) (w : F.V), v = F.act (1,g) w - w} := by
    rw [map_one]
    ext v
    constructor
    · rintro ⟨g,w,rfl⟩
      exact ⟨j g,w,rfl⟩
    rintro ⟨g,w,rfl⟩
    obtain ⟨g,rfl⟩ := j.surjective g
    exact ⟨g,w,rfl⟩
  exact congrArg (fun s : Set F.V ↦ (Submodule.span ℂ s).topologicalClosure) h

theorem coinvariants_pull {F : Action (H × U)} {Y : Action H} (h : F.Coinvariants Y) :
    (pull (i.prodCongr j).toMonoidHom F).Coinvariants (pull i.toMonoidHom Y) := by
  obtain ⟨q,hs,ho,hk,he⟩ := h
  refine ⟨q,hs,ho,hk.trans (relations_pull i j F).symm,fun g x ↦ ?_⟩
  change q (F.act (i g,j 1) x) = Y.act (i g) (q x)
  rw [map_one]
  exact he (i g) x

end Group

namespace Pair

/-- The direction of pullback is from actions in the new labels to
actions on the original real groups. -/
structure Coordinates (P Q : Pair) where
  source : P.source.G ≃* Q.source.G
  target : P.target.G ≃* Q.target.G
  e : P.W.V ≃L[ℂ] Q.W.V
  oscillator : ∀ g h w, e (P.W.act (g,h) w) = Q.W.act (target g,source h) (e w)
  onSource : ∀ X ∈ Q.source.cw, pull source.toMonoidHom X ∈ P.source.cw
  onTarget : ∀ Y, Y ∈ Q.target.cw ↔ pull target.toMonoidHom Y ∈ P.target.cw

namespace Coordinates

variable {P Q : Pair} (c : Coordinates P Q)
  {X : Action Q.source.G} {Y : Action Q.target.G}

def joint (f : Q.Joint X Y) :
    P.Joint (pull c.source.toMonoidHom X) (pull c.target.toMonoidHom Y) where
  B := {
    toFun := fun x ↦ (f.B x).comp c.e.toLinearEquiv.toLinearMap
    map_add' := fun x y ↦ LinearMap.ext fun w ↦
      congrArg (fun B : Q.W.V →ₗ[ℂ] Y.V ↦ B (c.e w)) (map_add f.B x y)
    map_smul' := fun z x ↦ LinearMap.ext fun w ↦
      congrArg (fun B : Q.W.V →ₗ[ℂ] Y.V ↦ B (c.e w)) (map_smul f.B z x) }
  continuous := f.continuous.comp (continuous_fst.prodMk (c.e.continuous.comp continuous_snd))
  equivariant g h x w := by
    change f.B (X.act (c.source h) x) (c.e (P.W.act (g,h) w)) = Y.act (c.target g) (f.B x (c.e w))
    rw [c.oscillator]
    exact f.equivariant (c.target g) (c.source h) x (c.e w)

theorem nonzero (f : Q.Joint X Y) (h : ∃ x w, f.B x w ≠ 0) :
    ∃ x w, (c.joint f).B x w ≠ 0 := by
  obtain ⟨x,w,h⟩ := h
  obtain ⟨w,rfl⟩ := c.e.surjective w
  exact ⟨x,w,h⟩

theorem related (h : Q.Related X Y) :
    P.Related (pull c.source.toMonoidHom X) (pull c.target.toMonoidHom Y) := by
  obtain ⟨hx,sx,hy,sy,f,hf⟩ := h
  exact ⟨c.onSource _ hx, simple_pull _ sx, (c.onTarget _).mp hy, simple_pull _ sy,
    c.joint f, c.nonzero f hf⟩

include c in
theorem howe (a : P.Howe) : Q.Howe where
  target h k := reflect_iso c.target (a.target (c.related h) (c.related k))
  source h k := reflect_iso c.source (a.source (c.related h) (c.related k))
  multiplicity hx sx hy sy f g hf := by
    obtain ⟨z,hz⟩ := a.multiplicity (c.onSource _ hx) (simple_pull _ sx)
      ((c.onTarget _).mp hy) (simple_pull _ sy) (c.joint f) (c.joint g) (c.nonzero f hf)
    refine ⟨z,fun x w ↦ ?_⟩
    obtain ⟨w,rfl⟩ := c.e.surjective w
    exact hz x w

include c in
theorem closed (a : P.Closed) : Q.Closed := by
  rintro Z hz F ⟨u,hu⟩ Y hY
  let v := CompletedTensor.congr (ContinuousLinearEquiv.refl ℂ Z.V) c.e
  refine (c.onTarget Y).mpr (a _ (c.onSource Z hz) _ ⟨v.trans u, ?_⟩ _
    (coinvariants_pull c.target c.source hY))
  intro g h x w
  change Z.V at x
  have hv (x : Z.V) (w : P.W.V) : v (pureTensor x w) = pureTensor x (c.e w) :=
    CompletedTensor.congr_pure _ _ _ _
  change u (v (pureTensor (Z.act (c.source h) x) (P.W.act (g,h) w))) =
    F.act (c.target g,c.source h) (u (v (pureTensor x w)))
  rw [hv, hv x w, c.oscillator]
  exact hu _ _ x (c.e w)

end Coordinates
end Pair
end BMSZ.Theory.GoodCoinvariant
