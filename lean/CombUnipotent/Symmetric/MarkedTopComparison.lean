import CombUnipotent.Symmetric.MarkedTopClasses

/-! # Reading the quotient of simple topological actions by algebraic classes -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open BMSZ.Theory

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The hypotheses concern the objects before taking any quotient. -/
structure ClassConditions (A : Set (Action G)) : Prop where
  finite (X : SimpleObject A) : FiniteDimensional ℂ X.val.V
  strong (X : SimpleObject A) (v : X.val.V) : Continuous fun g ↦ X.val.act g v
  lines (χ : G →* ℂ) : Continuous χ → lineAction χ ∈ A

variable [IsMulCommutative G] {A B : Set (Action G)} (h : ClassConditions A)

abbrev ContinuousClasses (G : Type) [Group G] [TopologicalSpace G] [IsMulCommutative G] :=
  {p : IrrepClasses G // Continuous (characterEquiv G p)}

def readObject (h : ClassConditions A) (X : SimpleObject A) : ContinuousClasses G :=
  letI := h.finite X
  ⟨(ofSimple X.val X.property.2).classOf,
    (class_continuous_iff X.val X.property.2).mpr (h.strong X)⟩

def makeObject (h : ClassConditions A) (p : ContinuousClasses G) : SimpleObject A :=
  ⟨lineAction (characterEquiv G p.val), h.lines _ p.property, lineAction_simple _⟩

include h in
theorem readObject_iff (X Y : SimpleObject A) :
    readObject h X = readObject h Y ↔ topClass X = topClass Y := by
  letI := h.finite X
  letI := h.finite Y
  rw [Subtype.ext_iff, topClass_eq]
  exact ofSimple_eq X.val Y.val X.property.2 Y.property.2

include h in
theorem read_make (p : ContinuousClasses G) : readObject h (makeObject h p) = p :=
  Subtype.ext (class_line_inverse p.val)

def continuousClassEquiv (h : ClassConditions A) : simpleClasses A ≃ ContinuousClasses G where
  toFun := Quotient.lift (readObject h) fun X Y e ↦
    (readObject_iff h X Y).mpr (@Quotient.sound _ (simpleSetoid A) X Y e)
  invFun p := topClass (makeObject h p)
  left_inv p := Quotient.inductionOn p fun X ↦
    (readObject_iff h _ X).mp (read_make h (readObject h X))
  right_inv := read_make h

include h in
theorem continuousClassEquiv_apply (X : SimpleObject A) :
    continuousClassEquiv h (topClass X) = readObject h X := rfl

include h in
theorem continuousClassEquiv_symm (p : ContinuousClasses G) :
    (continuousClassEquiv h).symm p = topClass (makeObject h p) := rfl

include h in
theorem continuousClassEquiv_action (X : SimpleObject A) (g : G) (v : X.val.V) :
    X.val.act g v = characterEquiv G (continuousClassEquiv h (topClass X)).val g • v := by
  letI := h.finite X
  exact (ofSimple X.val X.property.2).character_apply g v

include h in
theorem continuousClassEquiv_include (k : ClassConditions B) (i : A ⊆ B)
    (p : simpleClasses A) :
    continuousClassEquiv k (includeClasses i p) = continuousClassEquiv h p :=
  Quotient.inductionOn p fun _ ↦ rfl

include h in
theorem includeClasses_bijective (k : ClassConditions B) (i : A ⊆ B) :
    Function.Bijective (includeClasses i) := by
  have he : includeClasses i = (continuousClassEquiv h).trans (continuousClassEquiv k).symm := by
    funext p
    apply (continuousClassEquiv k).injective
    exact (continuousClassEquiv_include h k i p).trans
      ((continuousClassEquiv k).apply_symm_apply _).symm
  rw [he]
  exact ((continuousClassEquiv h).trans (continuousClassEquiv k).symm).bijective

/-- Both quotients have explicit canonical lines for their continuous classes. -/
def compareClasses (h : ClassConditions A) (k : ClassConditions B) :
    simpleClasses A ≃ simpleClasses B :=
  (continuousClassEquiv h).trans (continuousClassEquiv k).symm

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
