import CombUnipotent.Theory.WavefrontModel
import CombUnipotent.Analysis.IntegralThetaRegular

/-! # The complex induced variety in (9.33) and the support bound -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {o : Bool} {ys : DualPart}

/-- The columns of a zero block of size κ are the one-element list [κ].
This turns the ordinary Levi flag into the flag used in the rank bound. -/
theorem scalar_flag (h : Levi.Flag C T ys [finrank ℂ P] P) :
    Weak.InducingFlag C T (finrank ℂ P) ys P := by
  refine ⟨h.null,rfl,?_,fun j ↦ (h.residual j).le⟩
  intro v hv
  have hz : T.restrict h.invariant = 0 := by simpa using h.block.kill
  exact congrArg Subtype.val (DFunLike.congr_fun hz ⟨v,hv⟩)

/-- The same rank estimate applies to the full saturation and the
special component selected by the real isotropic flag in type D*. -/
theorem matrix_upper (s : Kind) (he : C.ε = if o then 1 else -1)
    (hp : 0 < finrank ℂ P) (hy : Parity o ys)
    (hd : finrank ℂ V = ys.sum + 2 * finrank ℂ P)
    (ht : T ∈ Counting.inducedVariety C s P ys [finrank ℂ P]) :
    Below T (Orbit.induce o (finrank ℂ P) ys) := by
  have hb (X) (hx : X ∈ Levi.locus C P ys [finrank ℂ P]) :
      Below X (Orbit.induce o (finrank ℂ P) ys) :=
    (scalar_flag hx.2).below hx.1 hd he hp hy
  unfold Counting.inducedVariety at ht
  split at ht
  · refine Weak.below_closure ?_ ht
    rintro Y ⟨X,hX,g,_,_,hg⟩
    have heq : Y = g.conj X := by
      ext v
      obtain ⟨v,rfl⟩ := g.surjective v
      simp [hg]
    rw [heq]
    exact (hb X hX).conj g
  · refine Weak.below_closure ?_ ht
    rintro _ ⟨X,hX,g,_,rfl⟩
    exact (hb X hX).conj g

end WavefrontRow
end BMSZ.Theory
