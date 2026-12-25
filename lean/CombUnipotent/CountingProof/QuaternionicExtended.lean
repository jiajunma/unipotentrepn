import CombUnipotent.CountingProof.QuaternionicShapes
import CombUnipotent.CountingProof.QuaternionicCycle

/-!
# The two quaternionic cycle maps on the original good-parity input

Use exactly the primitive subsets and Young diagram columns of (8.9).
The resulting maps include the empty and non-quasi-distinguished cases.
-/

namespace Quaternionic

open DualPart
open BMSZ.Orbit (SYD Signs)
open BMSZ.Orbit.SYD

variable {dp : DualPart} {γ : RootType} {p : Heights} {w : PPSet}

abbrev Selection (dp : DualPart) (γ : RootType) := {w // w ∈ selections dp γ}

def leftCols (dp : DualPart) (γ : RootType) (n : ℕ) (w : PPSet) (i : Fin n) : ℕ :=
  (shapes dp γ w).1.colLen (leftSlot γ i.val)

def rightCols (dp : DualPart) (γ : RootType) (n : ℕ) (w : PPSet) (i : Fin n) : ℕ :=
  (shapes dp γ w).2.colLen (rightSlot γ i.val)

abbrev paintC (dp : DualPart) (w : PPSet) :=
  CStar (leftCols dp .C (heights dp).n w) (rightCols dp .C (heights dp).n w)

abbrev paintD (dp : DualPart) (w : PPSet) :=
  DStar ((shapes dp .D w).1.colLen 0) (leftCols dp .D (heights dp.tail).n w)
    (rightCols dp .D (heights dp.tail).n w)

abbrev ExtC (dp : DualPart) := Σ w : Selection dp .C, paintC dp w.val
abbrev ExtD (dp : DualPart) := Σ w : Selection dp .D, paintD dp w.val

theorem Coordinates.left (h : Coordinates dp γ p) (w : PPSet) :
    leftCols dp γ p.n w = markedA p.a p.b (bits p.n w) :=
  funext fun i ↦ congrArg Prod.fst (h.shape w i)

theorem Coordinates.right (h : Coordinates dp γ p) (w : PPSet) :
    rightCols dp γ p.n w = markedB p.a p.b (bits p.n w) :=
  funext fun i ↦ congrArg Prod.snd (h.shape w i)

theorem leading_D (h : OrbitInput dp .D) (w : PPSet) :
    (shapes dp .D w).1.colLen 0 = leading dp := by
  rw [shapes_first_D,row,h.regular,leading]
  cases dp <;> rfl

theorem marked_C (h : OrbitInput dp .C) (w : PPSet) :
    paintC dp w = CStar (markedA (heights dp).a (heights dp).b (bits (heights dp).n w))
      (markedB (heights dp).a (heights dp).b (bits (heights dp).n w)) := by
  rw [paintC,(coordinates_C h).left,(coordinates_C h).right]

theorem marked_D (h : OrbitInput dp .D) (w : PPSet) :
    paintD dp w = DStar (leading dp)
      (markedA (heights dp.tail).a (heights dp.tail).b (bits (heights dp.tail).n w))
      (markedB (heights dp.tail).a (heights dp.tail).b (bits (heights dp.tail).n w)) := by
  rw [paintD,leading_D h,(coordinates_D h).left,(coordinates_D h).right]

theorem empty_C (h : OrbitInput dp .C) (hw : w ∈ selections dp .C) (t : paintC dp w) : w = ∅ := by
  rw [marked_C h] at t
  have hc := coordinates_C h
  exact hc.empty_selection hw (prop_10_1_CStar hc.ordered t).1

theorem empty_D (h : OrbitInput dp .D) (hw : w ∈ selections dp .D) (t : paintD dp w) : w = ∅ := by
  rw [marked_D h] at t
  have hc := coordinates_D h
  exact hc.empty_selection hw (prop_10_1_DStar hc.ordered t).1

def reduceSelection (F : PPSet → Type)
    (he : ∀ {w}, w ∈ selections dp γ → F w → w = ∅) :
    (Σ w : Selection dp γ, F w.val) ≃ F ∅ where
  toFun t := (he t.1.prop t.2) ▸ t.2
  invFun t := ⟨⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,t⟩
  left_inv := by
    rintro ⟨⟨w,hw⟩,t⟩
    have : w = ∅ := he hw t
    subst w
    rfl
  right_inv _ := rfl

def reduceC (h : OrbitInput dp .C) :
    ExtC dp ≃ CStar (heights dp).a (heights dp).b := by
  refine (reduceSelection (dp := dp) (γ := .C) (paintC dp) (empty_C h)).trans (Equiv.cast ?_)
  rw [marked_C h]
  congr 1 <;> funext i <;> simp [markedA,markedB]

def reduceD (h : OrbitInput dp .D) :
    ExtD dp ≃ DStar (leading dp) (heights dp.tail).a (heights dp.tail).b := by
  refine (reduceSelection (dp := dp) (γ := .D) (paintD dp) (empty_D h)).trans (Equiv.cast ?_)
  rw [marked_D h]
  congr 1 <;> funext i <;> simp [markedA,markedB]

def rowsOfC (h : OrbitInput dp .C) : ExtC dp → SYD :=
  evalC (input_C h).separated ∘ reduceC h

def rowsOfD (h : OrbitInput dp .D) : ExtD dp → SYD :=
  evalD (input_D h).tail.separated (input_D h).left ∘ reduceD h

theorem full_C (h : OrbitInput dp .C) :
    Corresponds .Cstar (bvCols dp .C) (rowsOfC h) (CStar.sign ∘ reduceC h) :=
  (correspondence_C (input_C h).separated (input_C h).cols).transport (reduceC h)

theorem full_D (h : OrbitInput dp .D) :
    Corresponds .Dstar (bvCols dp .D) (rowsOfD h) (DStar.signature ∘ reduceD h) :=
  (correspondence_D (input_D h).tail.separated (input_D h).tail.cols
    (input_D h).head (input_D h).left).transport (reduceD h)

theorem prop_11_18_C (h : OrbitInput dp .C) :
    Function.Injective (basis ∘ rowsOfC h) ∧
    Set.range (basis ∘ rowsOfC h) = Diagrams .Cstar (bvCols dp .C) :=
  (full_C h).prop_11_18

theorem prop_11_18_D (h : OrbitInput dp .D) :
    Function.Injective (basis ∘ rowsOfD h) ∧
    Set.range (basis ∘ rowsOfD h) = Diagrams .Dstar (bvCols dp .D) :=
  (full_D h).prop_11_18

/-- Equality of cycles already determines the C* descent, hence its signature. -/
theorem prop_11_19 (h : OrbitInput dp .D) {t u : ExtD dp}
    (he : basis (rowsOfD h t) = basis (rowsOfD h u)) :
    let d := descentD (input_D h).tail.separated (input_D h).left
    (d (reduceD h t)).sign = (d (reduceD h u)).sign := by
  rw [show t = u from (prop_11_18_D h).1 he]

theorem splits_nonempty (ho : Ordered p.a p.b) :
    Nonempty (Splits p.a p.b) ↔ Quasi p.a p.b := by
  constructor
  · rintro ⟨r⟩ i
    have := (r i).isLt
    omega
  · intro h
    exact ⟨fun i ↦ ⟨0,by have := ho.le h i; omega⟩⟩

theorem nonempty_C (h : OrbitInput dp .C) :
    (Nonempty (ExtC dp) ↔ DualPart.Quasi dp .C) ∧
    ((Diagrams .Cstar (bvCols dp .C)).Nonempty ↔ DualPart.Quasi dp .C) := by
  rw [← (full_C h).nonempty,and_self]
  exact ((reduceC h).trans (cycleC (input_C h).separated)).nonempty_congr.trans
    ((splits_nonempty (input_C h).ordered).trans (quasi_C h))

theorem nonempty_D (h : OrbitInput dp .D) :
    (Nonempty (ExtD dp) ↔ DualPart.Quasi dp .D) ∧
    ((Diagrams .Dstar (bvCols dp .D)).Nonempty ↔ DualPart.Quasi dp .D) := by
  rw [← (full_D h).nonempty,and_self]
  exact ((reduceD h).trans (cycleD (input_D h).tail.separated (input_D h).left)).nonempty_congr.trans
    ((splits_nonempty (input_D h).tail.ordered).trans (quasi_D h))

end Quaternionic
