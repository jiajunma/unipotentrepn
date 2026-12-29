import CombUnipotent.Howe.SmoothSignature
import CombUnipotent.Howe.Consequences
import CombUnipotent.Analysis.NativeClosure
import CombUnipotent.Howe.RealModel

/-!
# The tower of the normalized smooth oscillators

Use the same standard group each time a signature occurs. Allow any
simultaneous choice of normalized Schrödinger pairs on those groups.
The lift is the label of the Hausdorff coinvariants, with closure
supplied by the native theorem.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant

abbrev Choices := ∀ {s z w}, dual s z w → SchrödingerPair (groupAt s z) (groupAt s.dual w)

def standard : Choices := fun h ↦ pair h

variable (P : Choices)

def wave {s z w} (h : dual s z w) : Action ((groupAt s z).G × (groupAt s.dual w).G) :=
  (P h).howePair.W

def models : Models where
  G s z := (groupAt s z).G
  A := Index
  rep s z := model (cover s z) (tag s z)
  valid s z := admitted (cover s z) (tag s z)
  atlas s z := atlas s z
  pair := dual
  W s z w := if h : dual s z w then wave P h else GLUnitary.line 1

variable {s : Kind} {z w : Signs}

theorem oscillator (h : dual s z w) : (models P).W s z w = (P h).howePair.W := by
  unfold models
  dsimp only
  rw [dite_eq_left h]
  rfl

theorem native_pair (h : dual s z w) : (models P).dualPair s z w = (P h).howePair := by
  unfold Models.dualPair
  rw [oscillator P h]
  rfl

/-- All pairs of the smooth tower have real coordinates, for every choice of
normalized oscillators. No comparison of an abstract catalog is required here. -/
theorem real_model (h : dual s z w) : ((models P).dualPair s z w).RealModel := by
  rw [native_pair P h]
  exact Pair.RealModel.native (P h)

theorem stable : (models P).Stable := by
  intro s z w h
  rw [native_pair P h]
  exact (P h).howeClosure

def tower : Tower := (models P).tower (stable P)

theorem pair_iff : (tower P).pair s z w ↔ Valid s z.1 z.2 ∧ Valid s.dual w.1 w.2 := Iff.rfl

theorem parameter_pair (hz : Parameter.Valid s z) (hw : Parameter.Valid s.dual w) :
    (tower P).pair s z w := ⟨valid_of_parameter hz,valid_of_parameter hw⟩

theorem closed : (tower P).HoweCW := (models P).howeCW (stable P)

theorem degrees (h : dual s z w) : Nonempty ((models P).dualPair s z w).DegreeSpaces := by
  rw [native_pair P h]
  exact (P h).degree_spaces

theorem multiplicity : (tower P).HoweMultiplicity :=
  Models.multiplicity_of_degrees (stable P) (fun _ _ _ h ↦ (degrees P h).some)

theorem target_unique {x y v : (tower P).A}
    (h : (tower P).Corresponds s z w x y) (k : (tower P).Corresponds s z w x v) :
    y = v := Models.recover_target (stable P) (degrees P h.1).some h k

end BMSZ.Howe.SmoothTower
