import CombUnipotent.Construction.Parameters
import CombUnipotent.MYD.EndpointShape
import CombUnipotent.MYD.Quasi

/-!
# The endpoint rule and the map in Construction 2.4(b) = 3.16(b)

Fix a signature in type D. The label type includes the primitive choice
and the final determinant exponent. In (3.16) the lift depends on the
two signatures and the representation at the preceding stage. The rule
in the printed Definition 3.14 loses information before this lift.

The negative result is independent of all analytic properties of theta.
The positive result for the corrected rule concerns the input to the
lift. Proving injectivity on representations still uses the Howe and
cycle arguments.
-/

noncomputable section
namespace BMSZ.Construction.PrintedD
open DualPart Orbit Counting

variable {dp : DualPart} {z : Signs} {w : PPSet} {τ σ υ : PBP} {e : Fin 2}

abbrev Input (dp : DualPart) (z : Signs) :=
  (FixedSpecial dp .D z × Selected dp .D) × Fin (twists dp .D)

def paint (p : Input dp z) : PBP := p.1.1.val.val
def marking (p : Input dp z) : PPSet := p.1.2.val
def bottom (dp : DualPart) : Fin (twists dp .D) :=
  ⟨0, by unfold twists; split <;> decide⟩

def label (h : EndpointSource dp w z e τ) (δ : Fin (twists dp .D)) : Input dp z :=
  let u := (mem_extended _ _ _ _).mp h.1
  ((⟨⟨τ,u.2⟩,h.2.1⟩,⟨w,(mem_selections _ _ _).mpr u.1⟩),δ)

theorem mem (p : Input dp z) : (paint p,marking p) ∈ extended dp .D :=
  (mem_extended _ _ _ _).mpr ⟨(mem_selections _ _ _).mp p.1.2.prop,p.1.1.val.prop⟩

theorem form (p : Input dp z) : (paint p).γ = .D := p.1.1.val.prop.1

theorem ext {p q : Input dp z} (ht : paint p = paint q)
    (hw : marking p = marking q) (hd : p.2 = q.2) : p = q :=
  Prod.ext (Prod.ext (Subtype.ext (Subtype.ext ht)) (Subtype.ext hw)) hd

def down (p : Input dp z) : PBP :=
  (PBP.endpointDescent_existsUnique (form p)).exists.choose

theorem down_spec (p : Input dp z) : (paint p).EndpointDescent (down p) :=
  (PBP.endpointDescent_existsUnique (form p)).exists.choose_spec

theorem down_eq (h : EndpointSource dp w z e τ) (δ : Fin (twists dp .D))
    (hu : τ.EndpointDescent υ) : down (label h δ) = υ :=
  (PBP.endpointDescent_existsUnique hu.1).unique (down_spec (label h δ)) hu

/-- Data passed from one row to the next, together with both outer twists. -/
def step (p : Input dp z) : PBP × PPSet × Fin 2 × Fin (twists dp .D) :=
  (down p,(marking p).descend .D,(paint p).epsilon,p.2)

def intervalStep (p : Input dp z) : PBP × PPSet × Fin 2 × Fin (twists dp .D) :=
  ((paint p).descended,(marking p).descend .D,(paint p).epsilon,p.2)

/-- Changing the endpoint condition to the whole interval removes
every collision at this step for any fixed signature. -/
theorem interval_injective (dp : DualPart) (z : Signs) :
    Function.Injective (intervalStep (dp := dp) (z := z)) := by
  intro p q h
  simp only [intervalStep,Prod.mk.injEq,PPSet.descend_orthogonal (Or.inr rfl)] at h
  refine ext ?_ h.2.1 h.2.2.2
  apply prop_3_15_b (special_of_extended (mem p)) (special_of_extended (mem q))
    (Or.inr (form p)) (by rw [form,form]) (paint p).isDescent_descended
  · rw [h.1]
    exact (paint q).isDescent_descended
  · exact p.1.1.prop.trans q.1.1.prop.symm
  · exact h.2.2.1

theorem same_step (ht : EndpointSource dp w z e τ) (hs : EndpointSource dp w z e σ)
    (hτ : τ.EndpointDescent υ) (hσ : σ.EndpointDescent υ) (δ : Fin (twists dp .D)) :
    step (label ht δ) = step (label hs δ) := by
  unfold step
  rw [down_eq ht δ hτ,down_eq hs δ hσ]
  exact congrArg (fun j ↦ (υ,w.descend .D,j,δ)) (ht.2.2.trans hs.2.2.symm)

/-- Exact row criterion for injectivity of the printed input data
simultaneously on all real signatures. -/
theorem step_iff (hg : GoodParity dp .D) :
    (∀ z, Function.Injective (step (dp := dp) (z := z))) ↔
    row dp 3 = 0 ∨ row dp 3 < row dp 2 ∨ row dp 1 ≤ row dp 2 + 2 := by
  constructor
  · intro hi
    have h0 : PPSet.IsPrimitiveFor ∅ .D (row dp) := by
      simp [PPSet.IsPrimitiveFor,PPSet.HasPair]
    apply (endpoint_injective_iff_rows hg h0).mp
    intro z e τ σ υ ht hs hτ hσ
    exact congrArg paint (hi z (same_step ht hs hτ hσ (bottom dp)))
  · intro hr z p q h
    simp only [step,Prod.mk.injEq,PPSet.descend_orthogonal (Or.inr rfl)] at h
    refine ext ?_ h.2.1 h.2.2.2
    have hw := (mem_selections _ _ _).mp p.1.2.prop
    apply (endpoint_injective_iff_rows hg hw).mpr hr z (paint p).epsilon
      (paint p) (paint q) (down p)
    · exact ⟨mem p,p.1.1.prop,rfl⟩
    · exact ⟨by change (paint q,marking p) ∈ _; rw [h.2.1]; exact mem q,
        q.1.1.prop,h.2.2.1.symm⟩
    · exact down_spec p
    · rw [h.1]
      exact down_spec q

variable {A B : Type*}

/-- The type D branch of (3.16) with the final determinant in 3.16(b).
The operators are arbitrary functions on isomorphism classes, and can
include zero as a value. -/
def printed (child : PBP → PPSet → A) (theta : Signs → Signs → A → B)
    (neg det : Signs → ℕ → B → B) (p : Labels dp .D z) : B :=
  det z p.2.val (neg z (paint p).epsilon.val
    (theta z (down p).signature (child (down p) ((marking p).descend .D))))

variable (child : PBP → PPSet → A) (theta : Signs → Signs → A → B)
  (neg det : Signs → ℕ → B → B)

theorem factors {p q : Input dp z} (h : step p = step q) :
    printed child theta neg det p = printed child theta neg det q := by
  simp only [step,Prod.mk.injEq] at h
  unfold printed
  rw [h.1,h.2.1,h.2.2.1,h.2.2.2]

/-- Failure already at a prescribed marking and a prescribed final twist. -/
theorem collision (ht : EndpointSource dp w z e τ) (hs : EndpointSource dp w z e σ)
    (hτ : τ.EndpointDescent υ) (hσ : σ.EndpointDescent υ) (hne : τ ≠ σ)
    (δ : Fin (twists dp .D)) :
    ∃ p q : Labels dp .D z, p ≠ q ∧ marking p = w ∧ marking q = w ∧
      p.2 = δ ∧ q.2 = δ ∧ printed child theta neg det p = printed child theta neg det q :=
  ⟨label ht δ,label hs δ,fun h ↦ hne (congrArg paint h),rfl,rfl,rfl,rfl,
    factors child theta neg det (same_step ht hs hτ hσ δ)⟩

/-- A general obstruction for the full parameter map. No enumeration
of partitions and no assumption of a faithful theta lift is needed. -/
theorem failure_rows (hg : GoodParity dp .D)
    (he : row dp 2 = row dp 3) (hp : 0 < row dp 3) (hj : row dp 2 + 4 ≤ row dp 1) :
    ∃ z : Signs, ¬ Function.Injective
      (printed (dp := dp) (z := z) child theta neg det) := by
  by_contra! h
  have hs : ∀ z, Function.Injective (step (dp := dp) (z := z)) :=
    fun z _ _ hab ↦ h z (factors child theta neg det hab)
  have := (step_iff hg).mp hs
  omega

/-- The previously proved collision in the paper's (3.14) propagates
to the actual domain Labels at the same real form, for any choices of
the normalized operators used in (3.16). -/
theorem failure_53 :
    ¬ Function.Injective
      (printed (dp := [5,1,1,1]) (z := (5,3)) child theta neg det) := by
  obtain ⟨τ,σ,υ,ht,hs,hne,hz,hz',he,he',hτ,hσ,_⟩ := DualPart.endpointD_collision
  obtain ⟨p,q,hpq,_,_,_,_,heq⟩ := collision child theta neg det
    (w := ∅) (dp := [5,1,1,1]) (z := (5,3)) (e := 0)
    ⟨ht,hz,he⟩ ⟨hs,hz',he'⟩ hτ hσ hne (bottom _)
  exact fun hi ↦ hpq (hi heq)

/-- Independent statement of the collision with the two twists and the lift
expanded, over the label space from Construction.Parameters. -/
def failureSpec {A B : Type*} (child : PBP → PPSet → A) (theta : Signs → Signs → A → B)
    (neg det : Signs → ℕ → B → B) : Prop :=
  ¬ Function.Injective (fun p : Labels [5,1,1,1] .D (5,3) ↦
    det (5,3) p.2.val (neg (5,3) (paint p).epsilon.val
      (theta (5,3) (down p).signature (child (down p) ((marking p).descend .D)))))

/-- Independent statement for the entire family of shapes. -/
def rowsSpec {dp : DualPart} {A B : Type*}
    (child : PBP → PPSet → A) (theta : Signs → Signs → A → B)
    (neg det : Signs → ℕ → B → B) (_ : GoodParity dp .D)
    (_ : row dp 2 = row dp 3) (_ : 0 < row dp 3) (_ : row dp 2 + 4 ≤ row dp 1) : Prop :=
  ∃ z : Signs, ¬ Function.Injective (printed (dp := dp) (z := z) child theta neg det)

end BMSZ.Construction.PrintedD
