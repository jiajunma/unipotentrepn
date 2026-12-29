import CombUnipotent.Analysis.NativeTheta
import CombUnipotent.Howe.RelationSmooth
import CombUnipotent.Howe.Native
import CombUnipotent.Analysis.NativeQuotient
import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationQuotient

/-!
# The vertical quotient of an invariant relation

The kernel of the first projection is closed in the relation. Its
quotient carries the quotient topology and remains smooth of moderate
growth. A closed image statement for injections therefore suffices
for the ordinary projection problem, without any assumption on the
dimension of the kernel.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.StarExact Analysis.QuotientDual
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Theory.InducedUnitary (operators)

variable {A : ClassicalGroup} {d : A.CoverData}
  {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}

def ClosedInjections (d : A.CoverData) : Prop :=
  ∀ {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    {ρ : A.G →* (X →L[ℂ] X)} {τ : A.G →* (Y →L[ℂ] Y)},
    SmoothModerate A ρ → CasselmanWallach d τ →
    ∀ T : X →L[ℂ] Y, Function.Injective T → (∀ g x, T (ρ g x) = τ g (T x)) → IsClosed (Set.range T)

theorem ClosedInjections.closed (h : ClosedInjections d)
    (a : SmoothModerate A π) (b : CasselmanWallach d σ)
    (T : E →L[ℂ] F) (he : ∀ g x, T (π g x) = σ g (T x)) :
    IsClosed (Set.range T) := by
  have := a.poly
  have := a.separated
  have := a.count
  have := b.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := T.isClosed_ker
  have := first_quotient T.ker
  have stable (g : A.G) (x : E) (hx : x ∈ T.ker) : π g x ∈ T.ker := by
    change T (π g x) = 0
    rw [he, show T x = 0 from hx, map_zero]
  let τ := Globalization.quotient π T.ker stable
  let u := T.ker.liftQL T le_rfl
  have c : SmoothModerate A τ := a.descend T.ker.mkQL T.ker.isOpenMap_mkQ
    T.ker.mkQ_surjective (fun _ _ ↦ rfl) (QuotientAddGroup.completeSpace_right _ T.ker.toAddSubgroup)
  have hu : Function.Injective u := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := T.ker.mkQ_surjective y
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr hy)
  have hi : ∀ g y, u (τ g y) = σ g (u y) := by
    intro g y
    obtain ⟨x, rfl⟩ := T.ker.mkQ_surjective y
    exact he g x
  have eq : Set.range T = Set.range u := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨T.ker.mkQ x,rfl⟩
    rintro ⟨z,rfl⟩
    obtain ⟨x,rfl⟩ := T.ker.mkQ_surjective z
    exact ⟨x,rfl⟩
  exact eq.symm ▸ h c b u hu hi

theorem ClosedInjections.projections (h : ClosedInjections d) :
    (smoothCategory d).StrictProjections := by
  intro X hx Y hy L hc hs hd
  change CasselmanWallach d (operators X) at hx
  change CasselmanWallach d (operators Y) at hy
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
  have st (g : A.G) (x : X.V × Y.V) (hm : x ∈ L) :
      paired (operators X) (operators Y) g x ∈ L := hs g x.1 x.2 hm
  have hl := restricted_smooth (paired_smooth hx.toSmoothModerate hy.toSmoothModerate) L hc st
  let T := (ContinuousLinearMap.fst ℂ X.V Y.V).comp L.subtypeL
  have hf : IsClosed (Set.range T) := h.closed hl hx T (fun _ _ ↦ rfl)
  have ho : Function.Surjective T := by
    intro x
    change x ∈ Set.range T
    rw [← hf.closure_eq]
    exact hd x
  exact ⟨ho, projection_open hc ho⟩

end BMSZ.Howe.Scale
