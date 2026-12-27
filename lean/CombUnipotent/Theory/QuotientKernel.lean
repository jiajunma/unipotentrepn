import CombUnipotent.Theory.FineSubquotient

/-! # The actual closed kernel of an open equivariant quotient -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open UnitaryLift (ShortExact)
namespace Action
variable {G : Type} [Group G] {X Y : Action G} {p : X.V →L[ℂ] Y.V}

theorem Intertwines.stable (hp : X.Intertwines Y p) (g : G) :
    p.ker ≤ p.ker.comap (X.act g) := by
  intro x hx
  change p (X.act g x) = 0
  change p x = 0 at hx
  rw [hp,hx,map_zero]

def Intertwines.kernel (hp : X.Intertwines Y p) : Action G where
  V := p.ker
  act := X.act.subrepresentation p.ker hp.stable
  cont g := ((X.cont g).comp continuous_subtypeVal).subtype_mk _

def Intertwines.sequence (hp : X.Intertwines Y p) (hs : Function.Surjective p)
    (ho : IsOpenMap p) : ShortExact hp.kernel X Y where
  i := p.ker.subtypeL
  q := p
  inc _ _ := rfl
  proj := hp
  closed := p.isClosed_ker.isClosedEmbedding_subtypeVal
  openMap := ho
  onto := hs
  exactness := (Submodule.range_subtype p.ker).symm

theorem Quotient.sequence (h : X.Quotient Y) :
    ∃ U : Action G, Nonempty (ShortExact U X Y) := by
  obtain ⟨p,hp,hs,ho⟩ := h
  exact ⟨hp.kernel,⟨hp.sequence hs ho⟩⟩

end Action

end BMSZ.Theory
