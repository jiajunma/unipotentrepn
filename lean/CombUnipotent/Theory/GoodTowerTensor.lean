import CombUnipotent.Theory.GoodTowerDiagonal
import CombUnipotent.Theory.TypeAPacketMatch

/-! # The diagonal action on the smooth oscillator tensor -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

open Analysis (CompletedTensor pureTensor Model)
open Analysis.Heisenberg InducedUnitary

namespace Tensors
variable {T : Tower} {C : Charts T} {S A : Stage} {l : ℕ} {s : Kind} {z w : Signs}
  (W : Tensors T) (u : Position C S s z) (v : Position C A s.dual w)
  (Ω : Oscillator (S.G × A.G) l)

/-- The chosen realization concerns the oscillator alone. It does not refer
to any source member, any completed tensor or any theta lift. -/
def Realization : Prop :=
  ∃ i : Model l ≃L[ℂ] (W.W s z w).V, ∀ g h y,
    i ((Ω.atPoint (g,h)).op y) = (W.W s z w).act (u.group g,v.group h) (i y)

theorem model (q : W.Realization u v Ω) (hp : T.pair s z w)
    (a : T.A) (ha : a ∈ T.cw s.dual w) :
    Nonempty (OscillatorModel u v Ω a) := by
  obtain ⟨i,hi⟩ := q
  obtain ⟨m⟩ := W.actual s z w hp a ha
  let b := CompletedTensor.congr (ContinuousLinearEquiv.refl ℂ (T.rep s.dual w a).V) i
  let e := b.trans (equivalence m)
  have ep (x : (T.rep s.dual w a).V) (y : Model l) :
      e (pureTensor x y) = equivalence m (pureTensor x (i y)) := by
    change equivalence m (b (pureTensor x y)) = _
    apply congrArg (equivalence m)
    exact CompletedTensor.congr_pure _ _ _ _
  refine ⟨e,?_,?_⟩
  · intro h x y
    rw [ep, ep, ← intertwines m]
    apply congrArg (equivalence m)
    have he : i (source Ω h y) = (W.W s z w).act (1,v.group h) (i y) := by
      simpa only [map_one] using! hi 1 h y
    rw [he]
    exact (pure _ _ _ _ _ _).symm
  · intro g x y
    rw [ep, ep, ← intertwines m]
    apply congrArg (equivalence m)
    have he : i ((target Ω).act g y) = (W.W s z w).act (u.group g,1) (i y) := by
      simpa only [map_one] using! hi g 1 y
    rw [he]
    have q := pure (T.rep s.dual w a) (W.W s z w) (u.group g) 1 x (i y)
    rw [map_one] at q
    exact q.symm

end Tensors

end BMSZ.Theory.GoodTower
