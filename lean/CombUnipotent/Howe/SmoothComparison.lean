import CombUnipotent.Theory.NormalizedComparison
import CombUnipotent.Howe.SmoothTensor

/-!
# Identifying the projection for a tower label

The normalized oscillator used for a calculation may differ from the
one chosen for this tower. The comparison on Schwartz spaces and the
change of source representative induce the comparison on tensors.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant
open Analysis (CompletedTensor pureTensor Model)
open Analysis.Symplectic

variable (P : Choices) {s : Kind} {z w : Signs} (h : dual s z w)
  {x : Index} (hx : x ∈ (models P).valid s.dual w)
  (Q : SchrödingerPair (groupAt s z) (groupAt s.dual w))
  {X : Action (groupAt s.dual w).G}

abbrev output (P : Choices) (s : Kind) (z w : Signs) (x : Index) :=
  (tower P).rep s z ((tower P).lift s z w x)

section
variable {G H : Type} [Group G] [Group H] (F : Action (G × H))
  {Y : Action G} (j : Action.Match (quotient F) Y)

def classMap : F.V →L[ℂ] Y.V :=
  (equivalence j).toContinuousLinearMap.comp (Analysis.relations (right F)).mkQL

theorem classMap_spec :
    Function.Surjective (classMap F j) ∧ IsOpenMap (classMap F j) ∧
    (classMap F j).toLinearMap.ker = F.relations := by
  let N := Analysis.relations (right F)
  refine ⟨(equivalence j).surjective.comp N.mkQ_surjective,
    (equivalence j).isOpenMap.comp N.isOpenMap_mkQ,?_⟩
  rw [← GoodCoinvariant.relations]
  apply Submodule.ext
  intro u
  change equivalence j (N.mkQ u) = 0 ↔ u ∈ N
  exact Iff.trans (map_eq_zero_iff _ (equivalence j).injective) (Submodule.Quotient.mk_eq_zero N)
end

def projection : ((models P).tensor s z w x).V →L[ℂ] (output P s z w x).V :=
  classMap _ ((models P).comparison s z w x (stable P) h hx)

theorem projection_spec :
    Function.Surjective (projection P h hx) ∧ IsOpenMap (projection P h hx) ∧
    (projection P h hx).toLinearMap.ker = ((models P).tensor s z w x).relations :=
  classMap_spec _ ((models P).comparison s z w x (stable P) h hx)

include h in
theorem wave_equiv :
    ∃ i : Model Q.dim ≃L[ℂ] ((models P).W s z w).V,
      ∀ g k v, i ((Q.ω.atPoint (g,k)).op v) = ((models P).W s z w).act (g,k) (i v) := by
  rw [oscillator P h]
  obtain ⟨i,_,hi⟩ := Q.standard.equivalent (P h).standard (.inl Q.dual)
  exact ⟨i,fun g k ↦ hi (g,k)⟩

theorem lift_comparison
    (m : Action.Match X ((models P).rep s.dual w x)) :
    ∃ (i : Model Q.dim ≃L[ℂ] ((models P).W s z w).V)
      (e : LiftSpace Q.ω (operators X) ≃L[ℂ] (output P s z w x).V),
      (∀ g k v, i ((Q.ω.atPoint (g,k)).op v) = ((models P).W s z w).act (g,k) (i v)) ∧
      (∀ u, e ((differences Q.ω (operators X)).mkQ u) =
        projection P h hx (CompletedTensor.congr (equivalence m) i u)) ∧
      ∀ g u, e (full Q.ω (operators X) g u) = (output P s z w x).act g (e u) := by
  obtain ⟨i,hi⟩ := wave_equiv P h Q
  obtain ⟨f,hf,hg⟩ := quotient_classes Q X (F := (models P).tensor s z w x)
    (CompletedTensor.congr (equivalence m) i) (tensor_action Q m i hi)
  let j := (models P).comparison s z w x (stable P) h hx
  refine ⟨i,f.trans (equivalence j),hi,?_,?_⟩
  · intro u
    exact congrArg (equivalence j) (hf u)
  intro g u
  exact (congrArg (equivalence j) (hg g u)).trans (intertwines j g (f u))

end BMSZ.Howe.SmoothTower
