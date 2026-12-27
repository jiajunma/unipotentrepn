import CombUnipotent.Theory.GoodCoinvariantJoint
import CombUnipotent.Theory.GoodCoinvariantLength

/-! # A tower whose lifts are literally the full Hausdorff quotients -/

noncomputable section

namespace BMSZ.Theory.GoodCoinvariant
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower

variable {G H : Type} [Group G] [Group H] {F : Action (G × H)} {Y Z : Action G}

theorem changeModel (h : F.Coinvariants Y) (m : Action.Match Y Z) : F.Coinvariants Z := by
  obtain ⟨q,hs,ho,hk,hi⟩ := h
  refine ⟨(equivalence m).toContinuousLinearMap.comp q,
    (equivalence m).surjective.comp hs,(equivalence m).isOpenMap.comp ho,?_,?_⟩
  · rw [← hk]
    ext v
    change equivalence m (q v) = 0 ↔ q v = 0
    exact map_eq_zero_iff _ (equivalence m).injective
  · intro g v
    exact (congrArg (equivalence m) (hi g v)).trans (intertwines m g (q v))

/-- Ordinary representation data and chosen oscillators. They do not
include any labels for full lifts, or any operations on labels. -/
structure Models where
  G : Kind → Signs → Type
  [group : ∀ s z, Group (G s z)]
  A : Type
  rep : ∀ s z, A → Action (G s z)
  valid : Kind → Signs → Set A
  atlas : ∀ s z, Representatives (rep s z) (valid s z)
  pair : Kind → Signs → Signs → Prop
  W : ∀ s z w, Action (G s z × G s.dual w)

attribute [instance] Models.group

namespace Models
variable (M : Models) (s : Kind) (z w : Signs) (x : M.A)

abbrev dualPair : Pair :=
  ⟨category (M.atlas s.dual w),category (M.atlas s z),M.W s z w⟩

abbrev tensor := diagonal (M.rep s.dual w x) (M.W s z w)

abbrev full := quotient (M.tensor s z w x)

def Stable : Prop := ∀ s z w, M.pair s z w → (M.dualPair s z w).Closed

variable (k : M.Stable)
include k in
theorem member (hp : M.pair s z w) (hx : x ∈ M.valid s.dual w) :
    M.full s z w x ∈ (M.atlas s z).cw := by
  refine k _ _ _ hp _ ((M.atlas s.dual w).member x hx) (M.tensor s z w x) ?_ _ (canonical _)
  exact ⟨ContinuousLinearEquiv.refl ℂ _,fun g h y v ↦
    (GoodTower.pure (M.rep s.dual w x) (M.W s z w) g h y v).symm⟩

def lift : M.A :=
  if e : M.pair s z w ∧ x ∈ M.valid s.dual w then
    (M.atlas s z).label (M.member s z w x k e.1 e.2)
  else x

theorem valid_lift (hp : M.pair s z w) (hx : x ∈ M.valid s.dual w) :
    M.lift s z w x k ∈ M.valid s z := by
  rw [lift,dite_eq_left ⟨hp,hx⟩]
  exact (M.atlas s z).valid _

def comparison (hp : M.pair s z w) (hx : x ∈ M.valid s.dual w) :
    Action.Match (M.full s z w x) (M.rep s z (M.lift s z w x k)) := by
  rw [lift,dite_eq_left ⟨hp,hx⟩]
  exact (M.atlas s z).comparison _

def tower : Tower where
  G := M.G
  A := M.A
  rep := M.rep
  cw := M.valid
  pair := M.pair
  tensor := M.tensor
  lift s z w x := M.lift s z w x k
  coinvariants hp hx := changeModel (canonical _) (M.comparison _ _ _ _ k hp hx)

def representatives : Atlas (M.tower k) := M.atlas

theorem howeCW : (M.tower k).HoweCW := fun hp hx ↦ M.valid_lift _ _ _ _ k hp hx

def tensors : Tensors (M.tower k) where
  W := M.W
  actual _ _ _ _ _ _ := ⟨matchOfEquiv (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ rfl)⟩

end Models

end BMSZ.Theory.GoodCoinvariant
