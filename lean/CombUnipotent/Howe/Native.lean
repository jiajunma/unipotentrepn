import CombUnipotent.Howe.Quotients
import CombUnipotent.Howe.Strict
import CombUnipotent.Analysis.NativeAdmissible
import CombUnipotent.Analysis.NativeTheta

/-!
# Compact coefficients for the normalized classical pair

There are two different uses of admissibility. A single source coefficient
has finite rank for every smooth source of finite length. No finite length
is needed for averaging on a target. This allows simple open quotients to
be compared before proving finite length for the full theta representation.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open Theory Theory.GoodCoinvariant Theory.InducedUnitary
open OpenCell.Frechet MeasureTheory QuotientDual Symplectic RadialGrowth
open BMSZ.Howe
open scoped SchwartzMap

attribute [local instance] dk_compact dk_count dk_open dk_finite dk_inv dk_right
  Two.model_poly

variable {S A : ClassicalGroup} {d : A.CoverData}

/-- The ordinary single-group smooth globalization input, on exactly the
cover and the measure in the paper. -/
def RapidGeneration (d : A.CoverData) : Prop :=
  ∀ X : Action A.G, CasselmanWallach d (operators X) →
    Generated A.dg (Rapid A.dg (weight A.native.coord)) (operators X)
      (FiniteOrbit A.native.K.subtype (operators X))

theorem pointwise_growth {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
    (h : SmoothModerate A π) : Moderate (weight A.native.coord) π := by
  intro x p hp
  obtain ⟨n, q, _, he⟩ := h.growth p hp
  exact ⟨n, q x, fun g ↦ (he g x).trans_eq (mul_comm _ _)⟩

theorem RapidGeneration.projections (h : RapidGeneration d) :
    (smoothCategory d).StrictProjections := by
  intro X hx Y hy L hc hs hd
  change CasselmanWallach d (operators X) at hx
  change CasselmanWallach d (operators Y) at hy
  have := A.σfinite
  have := hx.poly
  have := hy.poly
  have := hx.count
  have := hy.count
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := hx.complete
  have := hy.complete
  have hl (x : X.V) (hx₀ : FiniteOrbit A.native.K.subtype (operators X) x) :=
    lift_finite (π := operators X) (σ := operators Y) (i := A.native.K.subtype)
      hc hs hd (fun x ↦ (hx.strong x).comp continuous_subtypeVal)
      (fun y ↦ (hy.strong y).comp continuous_subtypeVal) hx.admissible hx₀
  have ho := lift_generated (G := A.G) (dg := A.dg) (π := operators X) (σ := operators Y) hc hs
    hx.strong (pointwise_growth hx.toSmoothModerate)
    hy.strong (pointwise_growth hy.toSmoothModerate) (h X hx) hl
  exact ⟨ho, projection_open hc ho⟩

theorem orbit_pair {K I E F : Type*} [MeasurableSpace K] {μ : Measure K}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [PolynormableSpace ℂ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [PolynormableSpace ℂ F] {x : E} {y : F} {κ : K → ℂ}
    (i : K → I) (f : I → E) (g : I → F)
    (a : Represents μ (fun k ↦ κ k • f (i k)) x)
    (b : Represents μ (fun k ↦ κ k • g (i k)) y) :
    (x, y) ∈ orbitSpan (fun k ↦ (f k, g k)) :=
  average_pair_mem a b (Submodule.isClosed_topologicalClosure _)
    (fun k ↦ mem_orbitSpan _ (i k))

namespace SchrödingerPair

variable (P : SchrödingerPair S A)

/-- All smooth targets of moderate growth, before imposing finite length. -/
def smoothPair : GoodCoinvariant.Pair where
  source := P.howePair.source
  target := ⟨S.G, {Y | SmoothModerate S (operators Y)}⟩
  W := P.howePair.W

/-- The coefficient identities are tested entirely on Schwartz space. -/
def CompactColumn {N : Submodule ℂ (Model P.dim)} (C : P.howePair.Column N) : Prop :=
  (∃ κ : A.native.K → ℂ, Continuous κ ∧ FiniteKernel κ ∧
    ∀ w, Represents A.dk (fun k ↦ κ k • (P.ω.atPoint (1, k.val)).op w) (C.p w)) ∧
  (∃ κ : S.native.K → ℂ, Continuous κ ∧
    ∀ w, Represents S.dk (fun k ↦ κ k • (P.ω.atPoint (k.val, 1)).op w) (C.q w))

variable {P} {N : Submodule ℂ (Model P.dim)} {C : P.howePair.Column N}

def smoothColumn (C : P.howePair.Column N) : P.smoothPair.Column N :=
  ⟨C.v, C.p, C.q, C.left, C.right, C.targetCyclic, C.sourceCyclic⟩

theorem CompactColumn.source (h : P.CompactColumn C) {X : Action A.G}
    (hx : CasselmanWallach P.source (operators X)) : C.OnSource X := by
  obtain ⟨κ, hκ, hf, hm⟩ := h.1
  have := hx.poly
  have := hx.count
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have := hx.complete
  obtain ⟨T, ht, he⟩ := compact_average_finite A.dk (π := operators X)
    (i := A.native.K.subtype) hκ hf (fun x ↦ (hx.strong x).comp continuous_subtypeVal.inv)
    hx.admissible
  refine ⟨T.toLinearMap, ht, fun x w ↦ ?_⟩
  exact orbit_pair (κ := κ) (μ := A.dk) (fun k : A.native.K ↦ k.val)
    (fun h ↦ X.act h⁻¹ x) (fun h ↦ (P.ω.atPoint (1, h)).op w) (he x) (hm w)

theorem CompactColumn.target (h : P.CompactColumn C) {Y : Action S.G}
    (hy : SmoothModerate S (operators Y)) : C.OnTarget Y := by
  obtain ⟨κ, hκ, hm⟩ := h.2
  have := hy.poly
  have := hy.count
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  have := hy.complete
  obtain ⟨T, he⟩ := compact_average S.dk
    (T := fun k ↦ operators Y k.val) hκ (fun y ↦ (hy.strong y).comp continuous_subtypeVal)
  refine ⟨T, fun y w ↦ ?_⟩
  exact orbit_pair (κ := κ) (μ := S.dk) (fun k : S.native.K ↦ k.val)
    (fun g ↦ Y.act g y) (fun g ↦ (P.ω.atPoint (g, 1)).op w) (he y) (hm w)

theorem CompactColumn.admissible (h : P.CompactColumn C) : C.Admissible := by
  refine ⟨fun _ hx ↦ h.source hx, fun Y hy ↦ ?_⟩
  exact h.target (show CasselmanWallach P.target (operators Y) from hy).toSmoothModerate

theorem CompactColumn.smooth (h : P.CompactColumn C) : (smoothColumn C).Admissible :=
  ⟨fun _ hx ↦ h.source hx, fun _ hy ↦ h.target hy⟩

/-- An oscillator-only formulation of joint harmonic generation. -/
structure CompactLayers (P : SchrödingerPair S A) where
  piece : ℕ → Submodule ℂ (Model P.dim)
  total : Dense ((⨆ d, piece d : Submodule ℂ (Model P.dim)) : Set (Model P.dim))
  columns : ∀ d, piece d ≤ (P.howePair.lower piece d ⊔ Submodule.span ℂ
    {w | ∃ C : P.howePair.Column (P.howePair.lower piece d),
      P.CompactColumn C ∧ C.v = w}).topologicalClosure

namespace CompactLayers
variable (D : P.CompactLayers)

def degrees : P.howePair.DegreeSpaces where
  piece := D.piece
  total := D.total
  columns d := (D.columns d).trans (Submodule.topologicalClosure_mono
    (sup_le_sup_left (Submodule.span_mono (by
      rintro _ ⟨C, h, rfl⟩
      exact ⟨C, h.admissible, rfl⟩)) _))

def smoothDegrees : P.smoothPair.DegreeSpaces where
  piece := D.piece
  total := D.total
  columns d := (D.columns d).trans (Submodule.topologicalClosure_mono
    (sup_le_sup_left (Submodule.span_mono (by
      rintro _ ⟨C, h, rfl⟩
      exact ⟨smoothColumn C, h.smooth, rfl⟩)) _))

include D in
theorem howe (s : RapidGeneration P.source) (t : RapidGeneration P.target) : P.howePair.Howe :=
  D.degrees.howe s.projections t.projections

end CompactLayers
end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
