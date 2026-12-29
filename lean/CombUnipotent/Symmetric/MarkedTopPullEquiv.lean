import CombUnipotent.Symmetric.MarkedTopPullObjects

/-! # Contravariant transport of simple topological classes -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open BMSZ.Theory FiniteIrrep

variable {G H K : Type} [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsMulCommutative G] [IsMulCommutative H] [IsMulCommutative K]
  {A : Set (Action G)} {B : Set (Action H)} {C : Set (Action K)}
  (h : ClassConditions A) (k : ClassConditions B) (l : ClassConditions C)
  (e : G ≃* H) (he : Continuous e) (hi : Continuous e.symm)

/-- Use the actual continuous line. The chosen class of objects need only
contain these lines and satisfy its hypotheses on simple actions. -/
def topPullClass (h : ClassConditions A) (k : ClassConditions B) (e : G ≃* H)
    (he : Continuous e) (Q : simpleClasses B) : simpleClasses A :=
  let χ := (topCharacter k Q).comp e.toMonoidHom
  topClass ⟨lineAction χ,
    h.lines χ (top_continuous_comp e he _ (topCharacter_continuous k Q)),
    lineAction_simple χ⟩

theorem topPull_character (Q : simpleClasses B) :
    topCharacter h (topPullClass h k e he Q) = (topCharacter k Q).comp e.toMonoidHom :=
  top_read_line h _ (top_continuous_comp e he _ (topCharacter_continuous k Q))

theorem topPull_cancel (P : simpleClasses A) :
    topPullClass h k e he (topPullClass k h e.symm hi P) = P := by
  apply topCharacter_injective h
  rw [topPull_character, topPull_character, top_pull_cancel]

def topPullEquiv (h : ClassConditions A) (k : ClassConditions B)
    (e : G ≃* H) (he : Continuous e) (hi : Continuous e.symm) :
    simpleClasses B ≃ simpleClasses A where
  toFun := topPullClass h k e he
  invFun := topPullClass k h e.symm hi
  left_inv := topPull_cancel k h e.symm hi he
  right_inv := topPull_cancel h k e he hi

theorem topPullEquiv_character (Q : simpleClasses B) :
    topCharacter h (topPullEquiv h k e he hi Q) = (topCharacter k Q).comp e.toMonoidHom :=
  topPull_character h k e he Q

theorem topPullEquiv_iff (P : simpleClasses A) (Q : simpleClasses B) :
    topTransport e P Q ↔ P = topPullEquiv h k e he hi Q := by
  rw [topTransport_iff h k, ← topPullEquiv_character h k e he hi]
  exact (topCharacter_injective h).eq_iff

theorem topPullEquiv_refl :
    topPullEquiv h h (MulEquiv.refl G) continuous_id continuous_id =
      Equiv.refl (simpleClasses A) := by
  apply Equiv.ext
  intro P
  apply topCharacter_injective h
  exact topPullEquiv_character h h (MulEquiv.refl G) continuous_id continuous_id P

theorem topPullEquiv_trans (f : H ≃* K) (hf : Continuous f) (hj : Continuous f.symm) :
    topPullEquiv h l (e.trans f) (hf.comp he) (hi.comp hj) =
      (topPullEquiv k l f hf hj).trans (topPullEquiv h k e he hi) := by
  apply Equiv.ext
  intro R
  apply topCharacter_injective h
  rw [Equiv.trans_apply, topPullEquiv_character h k e he hi, topPullEquiv_character k l f hf hj,
    top_pull_compose]
  exact topPullEquiv_character h l (e.trans f) (hf.comp he) (hi.comp hj) R

end BMSZ.Counting.Symmetric.Marked.Cartan
