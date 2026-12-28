import CombUnipotent.Theory.WavefrontHistoryFrame
import CombUnipotent.Theory.WavefrontVectorSigns

/-! # Supplying a signed representative without parabolic registration -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)

/-- The target comparison may be supplied on any good filtration
of the section action, independently of the support calculation. -/
def TargetWitness (ρ : U.G →* (Y →L[ℂ] Y)) (n : real_target u) : Prop :=
  ∃ (M : Layers U.V Y)
      (g : Layers.Good (U.native.paths (Z.phase i).target.finite) U.native.K.subtype ρ M),
    letI := Polarized.graded_noetherian g
    let r := row_type (F := Z.family) (k := k)
    (point _ r (target_labels u) M.Gr n).SchmidVilonen r

/-- Matrix containment for the actual induced action, the target
rank comparison and the coefficient statement of Appendix A. The
preceding marked class fixes only the top part of the expansion. -/
def TargetInputs (v : ILS.MarkedCycle) (ρ : U.G →* (Y →L[ℂ] Y)) : Prop :=
  MatrixSupport Z u ρ ∧ ∃ (n : real_target u)
      (w : Expansion (flag u) (DualPart.momentDescent xs (q.1+q.2))),
    source_classes u v = top (flag u) w ∧
      TargetWitness Z u ρ n ∧ Appendix (flag u) w n

theorem TargetInputs.of_matrix (hm : MatrixSupport Z u ρ)
    {n : real_target u} (t : TargetComparison Z u hm n)
    (w : Expansion (flag u) (DualPart.momentDescent xs (q.1+q.2)))
    (hs : source_classes u v = top (flag u) w) (ht : Appendix (flag u) w n) :
    TargetInputs Z u v ρ :=
  ⟨hm,n,w,hs,⟨_,hm.choose_spec.1,t⟩,ht⟩

variable [T2Space X] [ContinuousSMul ℂ X] [SeparatingDual ℂ Y]
  (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (h : Setup s xs q)

include h hv ha in
/-- Both comparison theorems are proved for the same pair. -/
theorem TargetInputs.comparisons (t : TargetInputs Z u v ρ) :
    ∃ p : Pair Z u π ρ, p.source = source_classes u v ∧
      (model Z u p).SchmidVilonen ∧ (model Z u p).Barbasch := by
  obtain ⟨hm,n,w,hs,⟨M,g,sv⟩,ht⟩ := t
  let p := fromSource Z u ha n M g
  exact ⟨p,rfl,⟨source_comparison Z u ha hv p rfl,sv⟩,actual_barbasch Z u p h w hs ht hm⟩

section
variable {A : Stage} {U R : InductionStep.ClassicalGroup} {s : Kind}
    {xs : DualPart} {q : Signs} {i k : Cases s xs}
    (T : Weak.Diagrams A.toClassicalGroup U R s xs q i) (c : T.family.Coordinates k)
    {B : Smooth A} {N : ClassicalGroup.Sections U} {ψ : c.frame.native.large →* ℂ}
    (e : (assignment (T.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has B.π A.cycle)
    (hq : Setup s xs q)
    (hmem : A.cycle ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

include hq hmem e in
/-- The fixed representative need not appear in the local list. In
particular this construction works with the empty list of parabolics. -/
theorem TargetInputs.signed (D : LocalData) (r : Result B)
    (t : TargetInputs T c A.cycle N.τ) (w : VectorSection c ψ B.π N) :
    RepresentativeSign T c D B ψ := by
  let : UniformSpace B.E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup B.E := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace B.E := r.complete
  let S : ClassicalGroup.Sections A.toClassicalGroup := ⟨B.E,B.π⟩
  have : SeparatingDual ℂ N.X := Moment.separating
  obtain ⟨p,_,sv,hi⟩ := t.comparisons T c e hmem hq
  exact ⟨S,N,p,.proved sv hi,⟨w⟩,false,ContinuousLinearEquiv.refl ℂ B.E,
    fun _ _ ↦ (one_smul ℂ _).symm⟩

end

end WavefrontRow
end BMSZ.Theory
