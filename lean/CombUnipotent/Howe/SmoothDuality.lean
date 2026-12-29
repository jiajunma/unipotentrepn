import CombUnipotent.Howe.SmoothFinite
import CombUnipotent.Howe.RealDuality

/-!
# Howe duality and the occurring labels

On a fixed pair of real forms, restrict the graph to its two projections.
The source projection consists precisely of simple objects with nonzero
full lift. Both projections are one-to-one. We use the full lift only
to define the graph of its simple quotients.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant

variable (P : Choices) {s : Kind} {z w : Signs}

/-- Strict projections into the source category give the reverse implication. -/
theorem duality : (tower P).HoweDuality := by
  refine Models.duality_of_degrees (stable P) (fun _ _ _ h ↦ (degrees P h).some) ?_
  intro s z w h
  rw [native_pair P h]
  exact strict_projections (P h).source

theorem source_unique {x u y : Index}
    (h : (tower P).Corresponds s z w x y) (k : (tower P).Corresponds s z w u y) :
    x = u := (duality P).source h k

/-- The domain is specified by nonvanishing of the full lift. -/
def sources (s : Kind) (z w : Signs) : Set Index :=
  {x | (tower P).Irr s.dual w x ∧ Nontrivial (output P s z w x).V}

def targets (s : Kind) (z w : Signs) : Set Index :=
  {y | ∃ x, (tower P).Corresponds s z w x y}

theorem mem_sources {x y : Index} (h : (tower P).Corresponds s z w x y) :
    x ∈ sources P s z w := ⟨h.2.1,quotient_nonzero h.2.2.2 h.2.2.1.2⟩

theorem unique_quotient (h : dual s z w) (x : sources P s z w) :
    ∃! y, (tower P).Corresponds s z w x.val y :=
  (occurrence P h x.prop.1).mpr x.prop.2

def graph (h : dual s z w) : sources P s z w ≃ targets P s z w where
  toFun x := ⟨(unique_quotient P h x).exists.choose,x.val,(unique_quotient P h x).exists.choose_spec⟩
  invFun y := ⟨y.prop.choose,mem_sources P y.prop.choose_spec⟩
  left_inv x := Subtype.ext (source_unique P
    (show (∃ a, (tower P).Corresponds s z w a (unique_quotient P h x).exists.choose) from
      ⟨x.val,(unique_quotient P h x).exists.choose_spec⟩).choose_spec
    (unique_quotient P h x).exists.choose_spec)
  right_inv y := Subtype.ext (target_unique P
    (unique_quotient P h ⟨y.prop.choose,mem_sources P y.prop.choose_spec⟩).exists.choose_spec
    y.prop.choose_spec)

theorem graph_iff (h : dual s z w) (x : sources P s z w) (y : targets P s z w) :
    graph P h x = y ↔ (tower P).Corresponds s z w x.val y.val := by
  constructor
  · rintro rfl
    exact (unique_quotient P h x).exists.choose_spec
  intro e
  exact Subtype.ext (target_unique P (unique_quotient P h x).exists.choose_spec e)

end BMSZ.Howe.SmoothTower
