import CombUnipotent.Theory.GoodParameterPoint

/-! # Registering the translation and restriction problems on their actual labels -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

/-- The coherent continuation representation before evaluation.
Its auxiliary indexing set is discarded. The actual evaluation has
one coordinate per given representative. -/
structure Evaluation (k : Parameter) (U : Type) where
  problem : Packet
  partition : problem.xs = k.xs
  kind : problem.s = k.s
  signs : problem.z = k.z
  finite : Finite U
  ev : problem.cut.V →ₗ[ℂ] (U → ℂ)

namespace Evaluation
variable {k : Parameter} {U : Type} {D : LocalData} (e : Evaluation k U)

def packet : Packet :=
  letI := e.finite
  {e.problem with i := .I, U := U, irreds := Fintype.ofFinite U, ev := e.ev}

theorem connected (h : e.packet ∈ D.packets) : Connected D U k.xs k.s k.z .I :=
  ⟨e.packet,h,⟨Equiv.refl _⟩,e.partition,e.kind,e.signs,rfl⟩

end Evaluation

/-- For full orthogonal groups, record the operations on the actual
full packet and the chosen index set on the subgroup. -/
structure Restriction (U V : Type) where
  lies : U → V → Prop
  det : U → U
  odd : V → V

def Restriction.model {U V : Type} (f : Restriction U V) : IndexTwo :=
  ⟨U,V,f.lies,f.det,f.odd⟩

/-- In the disconnected case the coherent continuation problem is
registered on the subgroup. Only the Clifford input uses full labels. -/
def Problems (D : LocalData) (k : Parameter) (U : Type) : Prop :=
  if twists k.xs k.s = 1 then ∃ e : Evaluation k U, e.packet ∈ D.packets
  else ∃ (V : Type) (f : Restriction U V) (e : Evaluation k V),
    f.model ∈ D.restrictions ∧ e.packet ∈ D.packets

theorem Problems.full {D : LocalData} {k : Parameter} {U V : Type}
    (p : Problems D k U) (a : U ≃ V) : Full D V k.xs k.s k.z := by
  unfold Problems at p
  unfold Full
  split
  · rename_i h
    rw [ite_eq_left h] at p
    obtain ⟨e,he⟩ := p
    exact ⟨e.packet,he,⟨a.symm⟩,e.partition,e.kind,e.signs,rfl⟩
  · rename_i h
    rw [ite_eq_right h] at p
    obtain ⟨W,f,e,hf,he⟩ := p
    exact ⟨f.model,hf,⟨a.symm⟩,e.connected he⟩

end BMSZ.Theory.GoodParameter
