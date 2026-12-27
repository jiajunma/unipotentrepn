import CombUnipotent.Theory.BlockSeries
import CombUnipotent.Theory.FinePrincipal

/-! # Obtain the principal series comparison from the actual open quotient -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)
open Langlands (pull)
namespace CharacterSpace
variable {D : LocalData} [LocalAssumptions D] {T : Tower} {s : Kind} {z : Signs}
    {G : Type} [Group G] {A : CharacterSpace G} {I : Type} {b : A.Block I}
    {X Y : Action G} {f : G →* T.G s z} {u : Action (T.G s z)} {J : Set I} {a : T.A}
variable {r : FineExterior.Family A}

namespace Block.Chart
variable (c : b.Chart D f) (hx : X ∈ c.objects)
    (m : FineExterior.Model X r) (h : X.Quotient Y)

/-- No filtration or information about the kernel is required as input. -/
def compare (c : b.Chart D f) (hx : X ∈ c.objects) (m : FineExterior.Model X r)
    (h : X.Quotient Y) : Principal r b Y :=
  let U := h.sequence.choose
  let e := h.sequence.choose_spec.some
  let hu := (c.exact e hx).1
  { full := X
    kernel := U
    quotient := e
    total := (c.filtration hx).choose
    complement := (c.filtration hu).choose
    principal := (c.filtration hx).choose_spec
    rest := (c.filtration hu).choose_spec
    picture := m }

theorem compare_full : (c.compare hx m h).full = X := rfl

theorem image (hx : X ∈ c.objects) (h : X.Quotient Y) :
    ∃ w, A.Filtration b.π Y w := by
  obtain ⟨_,⟨e⟩⟩ := h.sequence
  exact c.filtration (c.exact e hx).2

end Block.Chart
end CharacterSpace

end BMSZ.Theory
