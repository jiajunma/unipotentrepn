import CombUnipotent.Howe.HilbertOrbit

/-!
# Strong mixed derivatives for bounded representations

There is one derivative for each word, in the indicated order.
A real linear intertwiner suffices for transporting the entire family.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis.Positive
open scoped Classical InnerProductSpace

variable {G Q H ι τ : Type} [Group G] [NormedAddCommGroup Q]
  [InnerProductSpace ℂ Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U : G →* (Q →L[ℂ] Q)) (p : ι → ℝ → G)

def Mixed (z : List ι → Q) : Prop :=
  ∀ i l, HasDerivAt (fun t ↦ U (p i t) (z l)) (z (i :: l)) 0

def SmoothVector (y : Q) : Prop := ∃ z, Mixed U p z ∧ z [] = y

theorem Mixed.unique {v w : List ι → Q} (hv : Mixed U p v) (hw : Mixed U p w)
    (he : v [] = w []) : v = w := by
  funext l
  induction l with
  | nil => exact he
  | cons i l ih =>
    have h := hv i l
    rw [ih] at h
    exact h.unique (hw i l)

theorem Mixed.map {V : G →* (H →L[ℂ] H)} (f : Q →L[ℝ] H)
    (he : ∀ g x, f (U g x) = V g (f x)) {z : List ι → Q} (hz : Mixed U p z) :
    Mixed V p (f ∘ z) := by
  intro i l
  simpa only [Function.comp_def,he] using f.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hz i l)

theorem SmoothVector.map {V : G →* (H →L[ℂ] H)} (f : Q →L[ℝ] H)
    (he : ∀ g x, f (U g x) = V g (f x)) {x : Q} (hx : SmoothVector U p x) :
    SmoothVector V p (f x) := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨_,hz.map U p f he,rfl⟩

theorem SmoothVector.reindex (f : τ → ι) {x : Q} (hx : SmoothVector U p x) :
    SmoothVector U (p ∘ f) x := by
  obtain ⟨z,hz,hx⟩ := hx
  exact ⟨z ∘ List.map f,fun i l ↦ hz (f i) (l.map f),hx⟩

def forget (V : Action G Q) : G →* (Q →L[ℂ] Q) where
  toFun g := (V g).toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := by ext x;rw [map_one];rfl
  map_mul' g k := by ext x;rw [map_mul];rfl

theorem unitary_mixed (V : Action G Q) (z : List ι → Q) :
    Mixed (forget V) p z ↔ CompactJet.StrongJet V p z := Iff.rfl

theorem unitary_vectors (V : Action G Q) (x : Q) :
    SmoothVector (forget V) p x ↔ CompactJet.StrongVector V p x := Iff.rfl

end BMSZ.Howe.HilbertOrbit
