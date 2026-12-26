import CombUnipotent.Specht.Stages

/-! # Recovering the two same-side predecessors from their positions and sizes -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Source Pieri
variable {col : Bool} {P Q : YoungDiagram}

theorem resting (t : Passage col false false P) :
    t = stationary col false false P :=
  Passage.ext (t.skipOne (by decide) ▸ (t.skipTwo (by decide)).symm) (t.skipTwo (by decide)).symm

def quiet (col : Bool) (P Q : YoungDiagram) : Slice col .absent () P Q :=
  ⟨⟨stationary _ _ _ _,stationary _ _ _ _⟩,rfl⟩

theorem quiet_unique (t : Slice col .absent () P Q) : t = quiet col P Q :=
  Subtype.ext (Stage.ext (resting t.val.left) (resting t.val.right))

abbrev Twice (col : Bool) (a b : ℕ) (P : YoungDiagram) :=
  Σ m : ↥(prior col b P), ↥(prior col a m.val)

def doublePassage {a b : ℕ} (t : Twice col a b P) : Passage col true true P :=
  ⟨t.2.val,t.1.val,(prior_spec.mp t.2.prop).1,(prior_spec.mp t.1.prop).1,
    fun h ↦ False.elim (h rfl),fun h ↦ False.elim (h rfl)⟩

def leftTwice (col : Bool) (a b : ℕ) (P Q : YoungDiagram) :
    Twice col a b P ≃ Slice col (.same false) (a,b) P Q := by
  let F : Twice col a b P → Slice col (.same false) (a,b) P Q :=
    fun t ↦ ⟨⟨doublePassage t,stationary _ _ _ _⟩,by
      simp [Stage.size,Stage.first,Stage.second,doublePassage,stationary,
        (prior_spec.mp t.2.prop).2,(prior_spec.mp t.1.prop).2]
      rfl⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · rintro ⟨⟨m,hm⟩,⟨s,hs⟩⟩ ⟨⟨n,hn⟩,⟨r,hr⟩⟩ h
    have he : m = n := congrArg (fun u ↦ u.val.left.mid) h
    have hf : s = r := congrArg (fun u ↦ u.val.left.start) h
    subst n r
    rfl
  · rintro ⟨⟨l,r⟩,ht⟩
    have hr := resting r
    subst r
    simp [Stage.size,Stage.first,Stage.second,stationary] at ht
    exact ⟨⟨⟨l.mid,prior_spec.mpr ⟨l.two,(Prod.mk.inj ht).2⟩⟩,
      ⟨l.start,prior_spec.mpr ⟨l.one,(Prod.mk.inj ht).1⟩⟩⟩,rfl⟩

def rightTwice (col : Bool) (a b : ℕ) (P Q : YoungDiagram) :
    Twice col a b Q ≃ Slice col (.same true) (a,b) P Q := by
  let F : Twice col a b Q → Slice col (.same true) (a,b) P Q :=
    fun t ↦ ⟨⟨stationary _ _ _ _,doublePassage t⟩,by
      simp [Stage.size,Stage.first,Stage.second,doublePassage,stationary,
        (prior_spec.mp t.2.prop).2,(prior_spec.mp t.1.prop).2]
      rfl⟩
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · rintro ⟨⟨m,hm⟩,⟨s,hs⟩⟩ ⟨⟨n,hn⟩,⟨r,hr⟩⟩ h
    have he : m = n := congrArg (fun u ↦ u.val.right.mid) h
    have hf : s = r := congrArg (fun u ↦ u.val.right.start) h
    subst n r
    rfl
  · rintro ⟨⟨l,r⟩,ht⟩
    have hl := resting l
    subst l
    simp [Stage.size,Stage.first,Stage.second,stationary] at ht
    exact ⟨⟨⟨r.mid,prior_spec.mpr ⟨r.two,(Prod.mk.inj ht).2⟩⟩,
      ⟨r.start,prior_spec.mpr ⟨r.one,(Prod.mk.inj ht).1⟩⟩⟩,rfl⟩

end BMSZ.Counting.Wreath
