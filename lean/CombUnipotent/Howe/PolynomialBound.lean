import CombUnipotent.Howe.ScaleWitness
import CombUnipotent.Howe.TraceRescaled
import CombUnipotent.Howe.EmbeddingBound
import CombUnipotent.Howe.InducedTopology

/-!
# Polynomial comparison and closed images on the real covers

At a bad sequence of scales the first derivative constraint excludes
the origin in every translate of the limiting Fourier support. On the
other hand the rescaled central equations force the coadjoint orbit
closure of every support point to contain zero.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Filter Topology
open scoped Matrix.Norms.Operator SchwartzMap

variable {S : ClassicalGroup} {d : S.CoverData}
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : S.G →* (E →L[ℂ] E)} {σ : S.G →* (F →L[ℂ] F)}
  {D : Fin (rank S) → E →L[ℂ] E}

theorem polynomial_bound (a : CasselmanWallach d π) (b : SmoothModerate S σ)
    (T : E →L[ℂ] F) (he : ∀ g x, T (π g x) = σ g (T x))
    (p : Controlled σ) (q : Controlled π)
    (hd : ∀ j, Generates π ((coordinates d).d j) (D j))
    (h : FixedBounds T p q D) : PowerBound T p q D := by
  have := a.poly
  have := a.count
  have := a.separated
  have := b.poly
  have := b.count
  have := b.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := b.complete
  have := Analysis.SectionTen.Moment.separating (X := E)
  by_contra hn
  obtain ⟨u⟩ := h.failure hn
  obtain ⟨L,M,ξ,ε,hL,hM,hξ,hε,hout⟩ :=
    u.witness (coordinates d) a.strong b.strong he hd
  have hr := (u.tends.mono_left Nat.hyperfilter_le_atTop).mono_right nhdsWithin_le_nhds
  obtain ⟨g,hg⟩ := scaled_trace_contract a a.strong q hd hr (.of_forall fun i ↦ (u.pos i).ne')
    u.norm hL hM hξ hε
  exact hout g hg

theorem closed_injection (a : SmoothModerate S π) (b : CasselmanWallach d σ)
    (T : E →L[ℂ] F) (hi : Function.Injective T) (he : ∀ g x, T (π g x) = σ g (T x)) :
    IsClosed (Set.range T) := by
  have := a.poly
  have := a.count
  have := a.separated
  have := b.poly
  have := b.count
  have := b.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := b.complete
  obtain ⟨p,D,_,hd,h⟩ := fixed_comparison a b T hi he
  obtain ⟨B,hB⟩ := (coordinates d).axes.generators b.toSmoothModerate
  have c := injective_length a b T hi he
  exact closed_range_of_power (coordinates d) T he (controlled a) (controlled b.toSmoothModerate)
    a.strong b.strong hd hB p (fun q ↦ polynomial_bound c b.toSmoothModerate T he p q hd (h q))

end BMSZ.Howe.Scale
