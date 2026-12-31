import CombUnipotent.Theory.Exhaust
import CombUnipotent.Continuation.Join

/-! # The two injections in the reduction diagram of Counting §9 -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Construction
open scoped Classical

variable {D : LocalData} [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  {xs : DualPart} {s : Kind} {z : Signs} {i : Branch} {U : Type}
open Counting.Continuation
variable {H R S G O : Type} {h : DualOrbit xs (root s)} {lower : H × R → S}

/-- Data for the first map in (9.5). For the split Cartan the map
X is Vogan's map on Weyl orbits of the parameters. -/
def FirstMap {B : Type} (h : DualOrbit xs (root s)) (a : H ≃ Bad.PAP (badDiagram h) s)
    (small : H → B) : Prop :=
  quaternionic s ∨
    ∃ (K T : Type) (param : Bad.PAP (badDiagram h) s → K) (view : B → T)
      (X : K → T), Function.Injective param ∧ Function.Injective X ∧
        ∀ u, view (small u) = X (param (a u))

theorem FirstMap.injective {B : Type} {a : H ≃ Bad.PAP (badDiagram h) s}
    {small : H → B} (m : FirstMap h a small) : Function.Injective small := by
  rcases m with hq|⟨K,T,param,v,X,hp,hX,hv⟩
  · have : Subsingleton (Bad.PAP (badDiagram h) s) := by
      simp only [Bad.PAP,Bad.free,hq,Bool.not_true,Bool.false_eq_true,ite_false]
      infer_instance
    exact fun _ _ _ ↦ a.injective (Subsingleton.elim _ _)
  · intro x y he
    exact a.injective (hp (hX (by rw [← hv,← hv,he])))

/-- The diagram contains neither of its two injectivity conclusions. -/
structure Diagram (h : DualOrbit xs (root s)) (lower : H × R → S) where
  B : Type
  gl : H ≃ Bad.PAP (badDiagram h) s
  small : H → B
  first : FirstMap h gl small
  join : B × R → S
  wall : OnPackets join
  commutes (x : H) (y : R) : lower (x,y) = join (small x,y)

namespace Diagram
variable (d : Diagram h lower)

include d in
theorem factor (hc : Connected D S xs s z .I)
    (hr : Connected D R (good xs s) s (reduced xs s z) .I) : Factorization h z lower where
  factors := ⟨d.B,d.small,d.join,d.first.injective,d.wall.injective,d.commutes⟩
  gl := Nat.card_congr d.gl
  residual := hr.residual h.good
  branching := hc.paths h

include d in
theorem thm_2_20 (hc : Connected D S xs s z .I)
    (hr : Connected D R (good xs s) s (reduced xs s z) .I)
    (hf : Fits xs s z) : Function.Bijective lower := by
  have := hc.finite
  have := hr.finite
  have : Finite H := Finite.of_equiv _ d.gl.symm
  exact (d.factor hc hr).bijective hf

include d in
theorem single (hc : Connected D S xs s z .I)
    (hr : Connected D R (good xs s) s (reduced xs s z) .I)
    (hf : Fits xs s z) (ht : twists (good xs s) s = 1) :
    Function.Bijective lower ∧ Construction.count? xs s z = some (Nat.card S) := by
  have := hc.finite
  have := hr.finite
  have : Finite H := Finite.of_equiv _ d.gl.symm
  obtain ⟨hb,he⟩ := thm_2_3_single (d.factor hc hr) hf ht
  exact ⟨hb,by rw [Construction.count?,ite_eq_left hc.valid,he]⟩

end Diagram

end BMSZ.Theory
