import CombUnipotent.MYD.Chain
import CombUnipotent.Classical.Signature
import CombUnipotent.CountingProof.Basic

/-!
# From painted bipartitions to the associated cycle

Use the one-based row numbers of BMSZ Definition 3.5 to interpret the zero-based
primitive pair indices. Descent (3.15) removes row one, including the pair starting
there if present. The resulting step data run in the reverse order, from the base
to the outermost painted bipartition.

The input paintings are supplied. The type check uses (3.11), including the test
for a c in the first column on descent from M. The conclusions concern each
surviving summand of a supplied chain. They do not assert that every painting
has a descent or that every resulting cycle is nonzero.
-/

/-- First row of the pair with zero-based index k, in the notation of Definition 3.5. -/
def RootType.pairStart (γ : RootType) (k : ℕ) : ℕ :=
  match γ with
  | .C | .M => 2 * k + 1
  | .Bplus | .Bminus | .D => 2 * k + 2

namespace PPSet

/-- The consecutive pair (i,i+1) is selected in ℘. Here i is a one-based row number. -/
def HasPair (wp : PPSet) (γ : RootType) (i : ℕ) : Prop :=
  ∃ k ∈ wp, γ.pairStart k = i

/-- Every pair starts at a positive row. -/
theorem HasPair.pos {wp : PPSet} {γ : RootType} {i : ℕ} (h : wp.HasPair γ i) : 0 < i := by
  obtain ⟨k, _, rfl⟩ := h
  cases γ <;> simp [RootType.pairStart]

/-- Index zero refers to (1,2) only for C/M. -/
theorem hasPair_one (wp : PPSet) (γ : RootType) :
    wp.HasPair γ 1 ↔ (γ = .C ∨ γ = .M) ∧ 0 ∈ wp := by
  cases γ <;> simp [HasPair, RootType.pairStart]

/-- For C/M, deleting the first row consumes one index. -/
theorem mem_descendCM (wp : PPSet) (k : ℕ) : k ∈ wp.descendCM ↔ k + 1 ∈ wp := by
  simp only [descendCM, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨i, ⟨hi, hp⟩, rfl⟩
    rwa [Nat.sub_add_cancel hp]
  · exact fun h ↦ ⟨k + 1, ⟨h, Nat.succ_pos _⟩, rfl⟩

/-- Equation (3.15). Both index rules implement the very same shift of row numbers. -/
theorem hasPair_descend (wp : PPSet) {γ δ : RootType} (hd : γ.IsLiftFrom δ)
    {i : ℕ} (hi : 0 < i) :
    (wp.descend γ).HasPair δ i ↔ wp.HasPair γ (i + 1) := by
  have cm : (∃ k ∈ wp.descendCM, 2 * k + 2 = i) ↔ ∃ k ∈ wp, 2 * k + 1 = i + 1 := by
    simp only [mem_descendCM]
    constructor
    · rintro ⟨k, hk, he⟩
      exact ⟨k + 1, hk, by omega⟩
    · rintro ⟨k, hk, he⟩
      exact ⟨k - 1, by rwa [show k - 1 + 1 = k by omega], by omega⟩
  have bd : (∃ k ∈ wp, 2 * k + 1 = i) ↔ ∃ k ∈ wp, 2 * k + 2 = i + 1 := by
    constructor <;> rintro ⟨k, hk, he⟩ <;> exact ⟨k, hk, by omega⟩
  rcases hd with rfl | rfl
  · cases γ <;> first | exact cm | exact bd
  · cases δ <;> first | exact cm | exact bd

/-- Selected pairs are primitive for the given one-based row lengths, padded by zeros.
Definition 3.5 excludes a positive odd difference, which gives a tailed pair instead. -/
def IsPrimitiveFor (wp : PPSet) (γ : RootType) (row : ℕ → ℕ) : Prop :=
  ∀ i, wp.HasPair γ i → row (i + 1) < row i ∧ (row i - row (i + 1)) % 2 = 0

/-- The surviving selected pairs are primitive in the diagram with its first row deleted. -/
theorem IsPrimitiveFor.descend {wp : PPSet} {γ δ : RootType} {row : ℕ → ℕ}
    (h : wp.IsPrimitiveFor γ row) (hd : γ.IsLiftFrom δ) :
    (wp.descend γ).IsPrimitiveFor δ (fun i ↦ row (i + 1)) := by
  intro i hi
  exact h (i + 1) ((wp.hasPair_descend hd hi.pos).mp hi)

end PPSet

noncomputable section

namespace PBP

/-- The exact pre-twist condition in (3.16), using the pair (1,2) before descent. -/
theorem toACStepData_epsilon_wp (τ : PBP) (wp : PPSet) :
    (τ.toACStepData wp).ε_wp = 1 ↔ wp.HasPair τ.γ 1 := by
  rw [PPSet.hasPair_one]
  simp only [toACStepData, PPSet.epsilon]
  split_ifs <;> simp_all

/-- The target label of the descent, with both extensions of B as in (3.11). -/
def nextType (τ : PBP) : RootType :=
  if h : τ.γ = .M then τ.descentType_M h else descentType τ.γ

/-- Reversing a descent gives an allowed lift even for B⁻. -/
theorem isLiftFrom_nextType (τ : PBP) : τ.γ.IsLiftFrom τ.nextType := by
  rw [nextType]
  split
  · rename_i h
    right
    unfold descentType_M
    split <;> exact h
  · left
    cases τ.γ <;> rfl

/-- The actual step has balanced signature at C/M, directly from the painted signature. -/
theorem toACStepData_compatible (τ : PBP) (wp : PPSet) :
    (τ.toACStepData wp).Compatible τ.nextType := by
  refine ⟨τ.isLiftFrom_nextType, fun h ↦ ?_⟩
  exact congrArg Int.ofNat (τ.signature_balanced h)

/-- Adjacent labels also give a Howe pair for the classical-space realizations. -/
theorem classicalSpace_dual_nextType (τ υ : PBP) (h : υ.γ = τ.nextType) :
    τ.classicalSpace.IsHoweDual υ.classicalSpace := by
  have hd := τ.isLiftFrom_nextType
  rw [← h] at hd
  rcases hd with he | he
  · exact τ.classicalSpace_dual υ he
  · exact (υ.classicalSpace_dual τ he).symm

/-- The type of the outermost painting. The empty list stands for the base. -/
def outerType (base : RootType) : List PBP → RootType
  | [] => base
  | τ :: _ => τ.γ

/-- The supplied paintings have the exact descent labels from (3.11).
This condition alone makes no assertion about how their cells are painted. -/
def FollowsTypes (base : RootType) : List PBP → Prop
  | [] => True
  | τ :: ts => outerType base ts = τ.nextType ∧ FollowsTypes base ts

/-- Read the primitive pairs from outside in, extracting each step before descending.
Appending the outer step last gives the inner-first order expected by AC.fold. -/
def toACChain : List PBP → PPSet → List ACStepData
  | [], _ => []
  | τ :: ts, wp => toACChain ts (wp.descend τ.γ) ++ [τ.toACStepData wp]

/-- Exactly one AC step is extracted for each non-base painting supplied. -/
theorem toACChain_length (ts : List PBP) (wp : PPSet) : (toACChain ts wp).length = ts.length := by
  induction ts generalizing wp with
  | nil => rfl
  | cons τ ts ih => simp only [toACChain, List.length_append, List.length_cons, List.length_nil, ih]

/-- The final lift target is the first painting in descent order. -/
theorem toACChain_finalType (base : RootType) (ts : List PBP) (wp : PPSet) :
    AC.finalType base (toACChain ts wp) = outerType base ts := by
  cases ts with
  | nil => rfl
  | cons τ ts =>
    rw [toACChain, AC.finalType_append]
    rfl

/-- Each nonempty list ends at the outer grading. -/
theorem toACChain_finalSign (base : RootType) (τ : PBP) (ts : List PBP) (wp : PPSet) :
    AC.finalSign base (toACChain (τ :: ts) wp) =
      ((τ.classicalSpace.gradingSignature.1 : ℤ), (τ.classicalSpace.gradingSignature.2 : ℤ)) := by
  rw [toACChain, AC.finalSign_append, τ.gradingSignature_eq]
  rfl

/-- The AC compatibility conditions follow from the type labels and counting the paintings. -/
theorem FollowsTypes.compatible {base : RootType} {ts : List PBP} (h : FollowsTypes base ts)
    (wp : PPSet) : AC.Compatible base (toACChain ts wp) := by
  induction ts generalizing wp with
  | nil => exact True.intro
  | cons τ ts ih =>
    rw [FollowsTypes] at h
    rw [toACChain, AC.compatible_append_iff, toACChain_finalType, h.1]
    exact ⟨ih h.2 _, τ.toACStepData_compatible wp, True.intro⟩

/-- Associated cycle computed from a supplied outer-first chain and initial ℘. -/
def paintedAC (base : RootType) (ts : List PBP) (wp : PPSet) : ACResult :=
  AC.fold base (toACChain ts wp)

/-- The base case has no lifts and reads no primitive pairs. -/
theorem paintedAC_nil (base : RootType) (wp : PPSet) : paintedAC base [] wp = AC.base base := rfl

/-- Equation (11.2) for the actual AC computation, including both optional twists. -/
theorem paintedAC_cons (base : RootType) (τ : PBP) (ts : List PBP) (wp : PPSet) :
    paintedAC base (τ :: ts) wp =
      AC.step (paintedAC base ts (wp.descend τ.γ)) τ.γ τ.signature.1 τ.signature.2 τ.epsilon
        (if τ.γ = .C ∨ τ.γ = .M then wp.epsilon else 0) := by
  rw [paintedAC, toACChain, AC.fold, List.foldl_append]
  rfl

/-- Validity and signature at the outermost painting, including every split output. -/
theorem paintedAC_valid_sign {base : RootType} {τ : PBP} {ts : List PBP}
    (h : FollowsTypes base (τ :: ts)) (wp : PPSet) :
    ∀ r ∈ paintedAC base (τ :: ts) wp, ILS.ValidFor r.2 τ.γ ∧
      ILS.sign r.2 =
        ((τ.classicalSpace.gradingSignature.1 : ℤ), (τ.classicalSpace.gradingSignature.2 : ℤ)) := by
  have ha := AC.fold_valid_sign base _ (h.compatible wp)
  rw [toACChain_finalType, toACChain_finalSign] at ha
  exact ha

/-- Relabeling the published cycle at the outer target suffices for the whole chain. -/
theorem paintedAC_relabel {base : RootType} {ts : List PBP}
    (h : FollowsTypes base ts) (wp : PPSet) :
    paintedAC base ts wp =
      (AC.foldPublished base (toACChain ts wp)).relabel (outerType base ts) := by
  rw [paintedAC, AC.fold_relabel (h.compatible wp).isLiftChain, toACChain_finalType]

/-! ## Checking the supplied paintings against BMSZ §3.3

The corrections below use the special shapes (3.7) from the construction paper.
The extra parameter ℘ of (3.8) is independent of these paintings.
-/

/-- The left shape in Lemma 3.7. -/
def nextShapeP (τ : PBP) : YoungDiagram :=
  if descentSide τ.γ = .L then τ.P.shape.shiftLeft else τ.P.shape

/-- The right shape in Lemma 3.7. -/
def nextShapeQ (τ : PBP) : YoungDiagram :=
  if descentSide τ.γ = .R then τ.Q.shape.shiftLeft else τ.Q.shape

/-- Test of Lemma 3.10 in the B⁺ branch. By (3.7), the length of column one of P is r₂/2. -/
def correctB (τ : PBP) : Prop :=
  let m := τ.P.shape.colLen 0
  m > 0 ∧ (τ.Q.paint (m - 1) 0 = .r ∨ τ.Q.paint (m - 1) 0 = .d)

/-- The D branch of Lemma 3.12, with the whole interval test of
[BMSZb] §10.4(a). An intervening c would give two c's in the tail.
For special shapes r₂ = r₃ > 0 is equivalent to the second column of
P having one more cell than the first column of Q. -/
def correctD (τ : PBP) : Prop :=
  let m := τ.P.shape.colLen 1
  let n := τ.P.shape.colLen 0
  m = τ.Q.shape.colLen 0 + 1 ∧
    τ.P.paint (m - 1) 0 = .r ∧ τ.P.paint (m - 1) 1 = .c ∧
    ∀ i < n, m - 1 ≤ i → τ.P.paint i 0 = .r ∨ τ.P.paint i 0 = .d

instance (τ : PBP) : Decidable τ.correctB := by unfold correctB; exact inferInstance
instance (τ : PBP) : Decidable τ.correctD := by unfold correctD; exact inferInstance

/-- Definition 3.14 on the left. Each correction changes only the bottom of column one. -/
def nextPaintP (τ : PBP) (i j : ℕ) : DRCSymbol :=
  match τ.γ with
  | .Bplus =>
    if τ.correctB ∧ i = τ.P.shape.colLen 0 - 1 ∧ j = 0 then .s
    else τ.descentPaintL_BM i j
  | .Bminus => τ.descentPaintL_BM i j
  | .D =>
    if τ.correctD ∧ i = τ.P.shape.colLen 1 - 1 ∧ j = 0 then .r
    else τ.descentPaintL_DC i j
  | .C => τ.descentPaintL_CD i j
  | .M => τ.descentPaintL_MB i j

/-- Definition 3.14 leaves the right painting of the naive descent unchanged. -/
def nextPaintQ (τ : PBP) (i j : ℕ) : DRCSymbol :=
  match τ.γ with
  | .Bplus | .Bminus => τ.descentPaintR_BM i j
  | .D => τ.descentPaintR_DC i j
  | .C => τ.descentPaintR_CD i j
  | .M => τ.descentPaintR_MB i j

/-- Check the label, both shapes, and every cell of a proposed descent on special shapes.
The input PBP type does not itself certify that the shapes arise from an orbit via (3.7). -/
structure IsDescent (τ υ : PBP) : Prop where
  label : υ.γ = τ.nextType
  shapeP : υ.P.shape = τ.nextShapeP
  shapeQ : υ.Q.shape = τ.nextShapeQ
  paintP : ∀ i j, (i, j) ∈ υ.P.shape → υ.P.paint i j = τ.nextPaintP i j
  paintQ : ∀ i j, (i, j) ∈ υ.Q.shape → υ.Q.paint i j = τ.nextPaintQ i j

/-- Check each consecutive descent and end at a supplied base with both shapes empty. -/
def IsDescentChain (base : PBP) : List PBP → Prop
  | [] => base.P.shape = ⊥ ∧ base.Q.shape = ⊥
  | τ :: ts => IsDescent τ (ts.headD base) ∧ IsDescentChain base ts

/-- Checking the full paintings implies the label compatibility required by AC.fold. -/
theorem IsDescentChain.followsTypes {base : PBP} {ts : List PBP} (h : IsDescentChain base ts) :
    FollowsTypes base.γ ts := by
  induction ts with
  | nil => exact True.intro
  | cons τ ts ih =>
    rw [IsDescentChain] at h
    refine ⟨?_, ih h.2⟩
    cases ts <;> exact h.1.label

/-- A checked chain has the outer grading signature on every surviving component. -/
theorem IsDescentChain.valid_sign {base τ : PBP} {ts : List PBP}
    (h : IsDescentChain base (τ :: ts)) (wp : PPSet) :
    ∀ r ∈ paintedAC base.γ (τ :: ts) wp, ILS.ValidFor r.2 τ.γ ∧
      ILS.sign r.2 =
        ((τ.classicalSpace.gradingSignature.1 : ℤ), (τ.classicalSpace.gradingSignature.2 : ℤ)) :=
  paintedAC_valid_sign h.followsTypes wp

end PBP
