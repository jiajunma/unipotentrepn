import CombUnipotent.Howe.CompactJetAction

/-!
# The weak and strong compact derivative equations agree

Differentiate the constant inner product of two moving vectors.
Conversely, a weak jet is an actual jet of the original space,
so that every one of its derivatives exists strongly.
-/

noncomputable section
namespace BMSZ.Howe.CompactJet
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.StarExact.Decay Theory.GoodSobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Theta Analysis.OpenCell.Closure Theory.GoodIntegral.Generation Theory.GoodOscillator

section Strong

variable {G K Q ι τ : Type} [Group G] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  (U : Analysis.Positive.Action G Q) (p : ι → ℝ → G)

def StrongJet (z : List ι → Q) : Prop :=
  ∀ i l, HasDerivAt (fun t ↦ U (p i t) (z l)) (z (i :: l)) 0

def StrongVector (y : Q) : Prop :=
  ∃ z, StrongJet U p z ∧ z [] = y

theorem StrongJet.reindex {z : List ι → Q} (h : StrongJet U p z) (f : τ → ι) :
    StrongJet U (p ∘ f) (z ∘ List.map f) := fun i w ↦ h (f i) (w.map f)

theorem StrongVector.reindex {y : Q} (h : StrongVector U p y) (f : τ → ι) :
    StrongVector U (p ∘ f) y := by
  obtain ⟨z,hz,e⟩ := h
  exact ⟨_,hz.reindex U p f,e⟩

theorem strong_skew {r : ℝ → G} (hr : r 0 = 1) {x v y z : Q}
    (hx : HasDerivAt (fun t ↦ U (r t) x) v 0)
    (hy : HasDerivAt (fun t ↦ U (r t) y) z 0) : ⟪x,z⟫_ℂ = -⟪v,y⟫_ℂ := by
  have h := hx.inner ℂ hy
  simp only [LinearIsometryEquiv.inner_map_map,hr,map_one] at h
  exact eq_neg_of_add_eq_zero_left (h.unique (hasDerivAt_const (0 : ℝ) _))

end Strong

variable {S : ClassicalGroup} {d : S.CoverData} (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
  (a : CasselmanWallach d π)
variable {H : Form E} (j : UnitaryForm.Space H) (u : UnitaryForm (fun g ↦ π g) H)

variable (d) in
def axes (i : CompactIndex S.space) (t : ℝ) := (compactLine d A i t).val

variable (d) in
theorem axes_direction (i : CompactIndex S.space) : Direction (axes d A i) :=
  let h := line_direction d A i
  ⟨continuous_subtypeVal.comp h.cont,congrArg Subtype.val h.zero,
    fun s t ↦ congrArg Subtype.val (h.add s t)⟩

theorem strong_iff {z : List (CompactIndex S.space) → j.H} :
    StrongJet (bridge a j u).act (axes d A) z ↔
      z ∈ domain (Sobolev.embedding j u) (Sobolev.generator d A w) := by
  constructor
  · intro h i l x
    exact strong_skew _ (axes_direction d A i).zero (axis_derivative A w a j u i x) (h i l)
  intro h
  obtain ⟨x,rfl,_⟩ := unique_lift A w a j u h
  exact fun i l ↦ axis_derivative A w a j u i _

theorem vector_iff (y : j.H) :
    StrongVector (bridge a j u).act (axes d A) y ↔ y ∈ Set.range j.embed := by
  let w' := a.toSmoothModerate.weakAction
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact lifts A w' a j u z ((strong_iff A w' a j u).mp hz)
  rintro ⟨x,rfl⟩
  exact ⟨_,(strong_iff A w' a j u).mpr
    (jet_mem _ _ (skew d A w' j u) x),rfl⟩

end BMSZ.Howe.CompactJet
