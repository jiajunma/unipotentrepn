import CombUnipotent.Theory.ParabolicCycles
import CombUnipotent.Theory.WavefrontFamilyFibres

/-! # One comparison for a family of actual graded modules -/

noncomputable section

namespace BMSZ.Theory.CycleData
open Module Orbit ClassicalSpace Analysis Cayley.KS

variable {ι V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {xs : DualPart} {s : Kind} (A : ι → CycleData C xs)

/-- The bounded loci and real cycles are indexed by the actual
parameters. Taking disjoint unions introduces no finiteness constraint. -/
def family : CycleData C xs where
  X := Σ i, (A i).X
  B := Fibres.family (fun i ↦ (A i).B)
  bounded := {x | x.2 ∈ (A x.1).bounded}
  ac x := Fibres.includeClass (fun i ↦ (A i).B) x.1 ((A x.1).ac x.2)
  wf x := (A x.1).wf x.2

theorem family_weak (i : ι) (x : (A i).X) :
    (family A).weak ⟨i,x⟩ = (A i).weak x :=
  Fibres.weak_includeClass (fun i ↦ (A i).B) i _

theorem family_sv (h : RowType C s 0) :
    (family A).SchmidVilonen h ↔ ∀ i, (A i).SchmidVilonen h := by
  constructor
  · intro t i x hx O R e
    rw [← family_weak A i x]
    exact t ⟨i,x⟩ hx O R e
  · rintro t ⟨i,x⟩ hx O R e
    rw [family_weak]
    exact t i x hx O R e

end BMSZ.Theory.CycleData
