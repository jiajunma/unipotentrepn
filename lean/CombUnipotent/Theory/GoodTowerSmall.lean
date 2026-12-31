import CombUnipotent.Theory.GoodTowerBinding

/-! # The zero-dimensional oscillator at the singleton partition -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

namespace Tensors

variable {T : Tower} {C : Charts T} {W : Tensors T} {D : LocalData} {L : Stages}
  {S A : Stage} {X : Smooth A} {xs : DualPart} {x : ℕ} (t : Theta S X x)

/-- The tensor product of two zero spaces has zero polarization.
Only this dimension of the chosen oscillator space is specified. -/
def ZeroSpace (W : Tensors T) (C : Charts T) : Prop :=
  ∀ {S A : Stage} {s z w}, Position C S s z → Position C A s.dual w →
    T.pair s z w → S.sig.dim = 0 → A.sig.dim = 0 →
      Nonempty ((W.W s z w).V ≃L[ℂ] ℂ)

theorem singleton {s z w} (u : Position C S s z) (v : Position C A s.dual w)
    (h : W.ZeroSpace C) (hp : T.pair s z w) (hd : S.sig.dim ≤ 1)
    (hs : S.linear) (ha : A.linear) : W.Realization u v t.Ω := by
  obtain ⟨hk,hs₀,_,_,ha₀⟩ := t.descent.small hd
  have ks : S.sig.kind ≠ .M := by rcases hk with e|e <;> rw [e] <;> decide
  have ka : A.sig.kind ≠ .M := by
    rw [t.descent.dual]
    rcases hk with e|e <;> rw [e] <;> decide
  have := Stage.trivial hs₀ (hs ks)
  have := Stage.trivial ha₀ (ha ka)
  have e : Nonempty (Analysis.Model t.l ≃L[ℂ] ℂ) := by
    rw [t.zero_variables hs₀]
    exact model_zero
  obtain ⟨j⟩ := h u v hp hs₀ ha₀
  refine ⟨e.some.trans j.symm, fun g k y ↦ ?_⟩
  rw [Subsingleton.elim g 1,Subsingleton.elim k 1,map_one,map_one,
    show ((1 : S.G),(1 : A.G)) = 1 from rfl,t.Ω.one,
    show ((1 : T.G s z),(1 : T.G s.dual w)) = 1 from rfl,map_one]
  rfl

theorem realize [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
    [hPrimitive : Fact (LocalData.PrimitiveOn D)] (r : RegisteredPlan (W.bind C D) L)
    (b : TowerForms r.plan C) (h : W.ZeroSpace C) (p : Paint (x :: xs)) :
    W.Realization (b.out p) (b.src p) (r.plan.next p).Ω := by
  by_cases hd : (L.obj p).sig.dim ≤ 1
  · obtain ⟨ha,hs,_⟩ := (selected r p).small hd
    exact singleton _ _ _ h (b.pairs p) hd hs ha
  exact large r p (by omega) (b.out p) (b.src p)

end Tensors

end BMSZ.Theory.GoodTower
