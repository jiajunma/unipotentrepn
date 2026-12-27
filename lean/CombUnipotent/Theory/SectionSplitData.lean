import CombUnipotent.Theory.SectionGLCompact
import CombUnipotent.Theory.FineSections

/-! # The real outer quotient at the parameter used by the signed Weyl calculation -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory InducedUnitary
open SmoothInduction SmoothInduction.Outer
open GLUnitary (twist line FromCharacter)
namespace GLPrincipal
variable {G : Type} [Group G] {Y W : Action G}
    {xs : DualPart} {s : Kind} {h : DualOrbit xs (root s)} {a : Bad.PAP (badDiagram h) s}

def bottom (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s) :
    Factors (bad xs s) →* ℂ :=
  signs (hb := h.gl_sorted) (underlying _ s a)

/-- The ordinary full series at the actual ordered split Cartan parameter,
written by induction in stages. Both section spaces have the same
outer parabolic, with a possible common genuine character. -/
structure Stages (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    (Y W : Action G) where
  [top : TopologicalSpace G]
  X : Action (Factors (bad xs s))
  principal : FromCharacter (upper (bad xs s)) (splitCharacter h a) X
  positive : ∀ g, principal.split.δ g = modulus g
  globalSections : FineSections.Global principal
  H : Type
  [group : Group H]
  Q : Subgroup G
  K : Subgroup G
  [meas : MeasurableSpace K]
  dk : Measure K
  directions : Set (ℝ → K)
  outer : Decomposition Q dk
  u : H →* Factors (bad xs s)
  t : Q →* Factors (bad xs s)
  τ : H →* ℂ
  S : Sections outer (twist u τ X) Y
  R : Sections outer (line (τ * (bottom h a).comp u)) W
  same : Coordinates S R t
  compact : ∀ q : Q, q.val ∈ K → t q ∈ principal.K
  full : CompactSections S directions
  scalar : CompactSections R directions

theorem Stages.quotient (P : Stages h a Y W) : Y.Quotient W := by
  let := P.top
  let := P.group
  let := P.meas
  have hd : Continuous P.principal.split.δ :=
    (funext P.positive).symm ▸ FineSections.modulus_continuous _
  let d := splitData h a P.principal P.positive
  have hf := FineSections.global_full d (FineSections.upper_closed _) hd P.globalSections
  exact d.compact hf P.same P.compact P.full P.scalar

end GLPrincipal

end BMSZ.Theory
