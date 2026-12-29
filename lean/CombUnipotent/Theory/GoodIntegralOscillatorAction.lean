import CombUnipotent.Theory.GoodIntegralOscillatorChoice

/-! # The normalized two-group oscillator on prescribed group coordinates -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis (Kind Model)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.Heisenberg Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open Module

namespace OscillatorChoice

attribute [local instance] ClassicalGroup.locally

variable {S A U R : ClassicalGroup}

variable {G H : Type} [Group G] [Group H]
  (i : S.G ≃* G) (j : A.G ≃* H)

def Realizes (W : Action (G × H)) (P : Standard S A) : Prop :=
  ∃ t : Model P.l ≃L[ℂ] W.V, ∀ g h x, t ((P.Ω.atPoint (g,h)).op x) = W.act (i g,j h) (t x)

theorem realizes (P : Standard S A) : Realizes i j (action i j P) P := by
  refine ⟨ContinuousLinearEquiv.refl ℂ _,fun g h x ↦ ?_⟩
  change _ = (P.Ω.atPoint (i.symm (i g),j.symm (j h))).op x
  rw [i.symm_apply_apply,j.symm_apply_apply]
  rfl

theorem Realizes.change {P Q : Standard S A} {W : Action (G × H)}
    (h : Two.Fock.Matching S.sig A.sig) (hp : Realizes i j W P) : Realizes i j W Q := by
  obtain ⟨t,ht⟩ := hp
  obtain ⟨u,_,hu⟩ := Q.equivalent P h
  refine ⟨u.trans t,fun g k x ↦ ?_⟩
  rw [ContinuousLinearEquiv.trans_apply,hu,ht]
  rfl

def realFormAction {D : LocalData} {M : Models} {s : Kind} {z w : Signs}
    (f : RealForm D M s z) (p : RealForm D M s.dual w) :
    Action (M.G s z × M.G s.dual w) :=
  action f.chart p.chart (exists_standard f.cover p.cover
    (.inl (by rw [f.kind,p.kind]))).some

theorem realFormAction_realizes {D : LocalData} {M : Models} {s : Kind} {z w : Signs}
    (f : RealForm D M s z) (p : RealForm D M s.dual w) (P : Standard f.base p.base) :
    Realizes f.chart p.chart (realFormAction f p) P :=
  Realizes.change f.chart p.chart (.inl (by rw [f.kind,p.kind])) (realizes _ _ _)

end OscillatorChoice

end BMSZ.Theory.GoodIntegral
