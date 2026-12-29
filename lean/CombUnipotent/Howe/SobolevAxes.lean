import CombUnipotent.Howe.SobolevDomination

/-!
# Compact words controlling first derivatives

Append compact generators on the right. The empty word and the
one-letter words suffice for every first derivative by the Cartan
decomposition and the energy estimate.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Theta

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable {H : Form E} (j : UnitaryForm.Space H)

def generator (i : CompactIndex S.space) : E →L[ℂ] E :=
  WeakAction.operator d w (toTangent S (A.a i))

def word : List (CompactIndex S.space) → (E →L[ℂ] E)
  | [] => ContinuousLinearMap.id ℂ E
  | i :: l => (word l).comp (generator d A w i)

def ByCompact (f : E → ℝ) : Prop :=
  Dominated (fun T ↦ T ∈ Set.range (word d A w)) (fun x ↦ ‖j.embed x‖) f

theorem word_bound (l : List (CompactIndex S.space)) :
    ByCompact d A w j (fun x ↦ ‖j.embed (word d A w l x)‖) :=
  Dominated.single (T := word d A w l) ⟨l,rfl⟩

theorem empty_bound : ByCompact d A w j (fun x ↦ ‖j.embed x‖) :=
  word_bound d A w j []

theorem append_bound {f : E → ℝ} (h : ByCompact d A w j f) (i : CompactIndex S.space) :
    ByCompact d A w j (fun x ↦ f (generator d A w i x)) := by
  refine Dominated.comp h (generator d A w i) ?_
  rintro _ ⟨l,rfl⟩
  exact ⟨i::l,rfl⟩

variable [PolynormableSpace ℂ E] [SeparatingDual ℂ E]

theorem compact_bound (i : CompactIndex S.space) :
    ByCompact d A w j (fun x ↦ ‖j.embed (derived d w (A.a i) x)‖) :=
  word_bound d A w j [i]

variable (a : CasselmanWallach d π) (u : UnitaryForm (fun g ↦ π g) H)
include a u

theorem split_bound (k : SplitIndex S.space) :
    ByCompact d A w j (fun x ↦ ‖j.embed (derived d w (A.p k) x)‖) := by
  obtain ⟨C,hC,he⟩ := split_axis_bound d A w u a j
  let s := insert (word d A w []) (Finset.univ.image fun i ↦ word d A w [i])
  refine ⟨s,C,hC,?_,fun x r hr ht ↦ he x r hr (ht _ (Finset.mem_insert_self _ _))
    (fun i ↦ ht _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) k⟩
  intro T hT
  rcases Finset.mem_insert.mp hT with rfl | hT
  · exact ⟨[],rfl⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hT
  exact ⟨[i],rfl⟩

theorem axis_bound (i : CompactIndex S.space ⊕ SplitIndex S.space) :
    ByCompact d A w j (fun x ↦ ‖j.embed (derived d w (A.axis i) x)‖) := by
  cases i with
  | inl i => exact compact_bound d A w j i
  | inr k => exact split_bound d A w j a u k

theorem derived_bound (X : real S.space) :
    ByCompact d A w j (fun x ↦ ‖j.embed (derived d w X x)‖) := by
  have hd := Dominated.sum Finset.univ
    (fun i x ↦ ‖tracePair S.sig (A.dualAxis i) X‖ * ‖j.embed (derived d w (A.axis i) x)‖)
    (fun i _ ↦ Dominated.scale (axis_bound d A w j a u i) (norm_nonneg _))
  refine hd.mono fun x ↦ ?_
  have e := congrArg (fun Y ↦ j.embed (derived d w Y x)) (A.forward X)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    LinearMap.map_smul_of_tower] at e
  rw [← e]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_smul]

theorem operator_bound (X : tangentSpace S) :
    ByCompact d A w j (fun x ↦ ‖j.embed (WeakAction.operator d w X x)‖) := by
  obtain ⟨_,Y,hY,rfl⟩ := X
  exact derived_bound d A w j a u ⟨Y,hY⟩

end BMSZ.Howe.Sobolev
