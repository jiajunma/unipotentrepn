import CombUnipotent.Howe.IntegralSplit

/-!
# Exactness for a unitarizable middle representation

The input spaces are smooth Casselman–Wallach representations.
The integral data may be chosen independently, even with different
normalizations. Positivity of the lifted forms is not needed here.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open MeasureTheory.Measure
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

namespace IntegralModel

variable {S A : ClassicalGroup} {Q : SchrödingerPair S A}
  {X Y Z : Action A.G} {m n l : Measure A.G} [m.IsHaarMeasure] [n.IsHaarMeasure]
  [l.IsHaarMeasure] (D : IntegralModel Q X m) (F : IntegralModel Q Y n)
  (L : IntegralModel Q Z l)
  (f : X.V →L[ℂ] Y.V) (hf : X.Intertwines Y f)
  (g : Y.V →L[ℂ] Z.V) (hg : Y.Intertwines Z g)

theorem integralMap_complex (h : ∀ x, g (f x) = 0) (x : D.left.V) :
    F.integralMap L g hg (D.integralMap F f hf x) = 0 := by
  have e : g.comp f = 0 := ContinuousLinearMap.ext h
  have i : X.Intertwines Z (g.comp f) := fun a z ↦
    (congrArg g (hf a z)).trans (hg a (f z))
  have m := D.integralMap_comp F f hf L g hg i
  have z : D.integralMap L (g.comp f) i = 0 := by
    generalize g.comp f = u at e i ⊢
    subst u
    exact D.integralMap_zero L
  exact DFunLike.congr_fun (m.symm.trans z) x

theorem integralMap_decomposition (r : Y.V →L[ℂ] X.V) (hr : Y.Intertwines X r)
    (s : Z.V →L[ℂ] Y.V) (hs : Z.Intertwines Y s)
    (h : ∀ y, f (r y) + s (g y) = y) (y : F.left.V) :
    D.integralMap F f hf (F.integralMap D r hr y) +
      L.integralMap F s hs (F.integralMap L g hg y) = y := by
  have i : Y.Intertwines Y (f.comp r) := fun a v ↦
    (congrArg f (hr a v)).trans (hf a (r v))
  have j : Y.Intertwines Y (s.comp g) := fun a v ↦
    (congrArg s (hg a v)).trans (hs a (g v))
  have e : f.comp r + s.comp g = ContinuousLinearMap.id ℂ Y.V := ContinuousLinearMap.ext h
  have k : Y.Intertwines Y (f.comp r + s.comp g) := by rw [e];exact fun _ _ ↦ rfl
  have u := F.integralMap_add F (f.comp r) i (s.comp g) j k
  have a := F.integralMap_comp D r hr F f hf i
  have b := F.integralMap_comp L g hg F s hs j
  rw [a,b] at u
  have z : F.integralMap F (f.comp r + s.comp g) k = ContinuousLinearMap.id ℂ _ := by
    generalize f.comp r + s.comp g = w at e k ⊢
    subst w
    exact F.integralMap_id
  exact DFunLike.congr_fun (u.symm.trans z) y

theorem integralMap_exact_of_split (h : Function.Exact f g)
    (r : Y.V →L[ℂ] X.V) (hr : Y.Intertwines X r)
    (s : Z.V →L[ℂ] Y.V) (hs : Z.Intertwines Y s)
    (he : ∀ y, f (r y) + s (g y) = y) :
    Function.Exact (D.integralMap F f hf) (F.integralMap L g hg) := by
  intro y
  constructor
  · intro hy
    refine ⟨F.integralMap D r hr y,?_⟩
    have p := D.integralMap_decomposition F L f hf g hg r hr s hs he y
    rwa [hy,map_zero,add_zero] at p
  · rintro ⟨x,rfl⟩
    exact D.integralMap_complex F L f hf g hg (fun t ↦ (h _).mpr ⟨t,rfl⟩) x

theorem integralMap_short_exact (hi : Function.Injective f) (hs : Function.Surjective g)
    (h : Function.Exact f g) (u : Unitarizable Y) :
    Function.Injective (D.integralMap F f hf) ∧
    Function.Exact (D.integralMap F f hf) (F.integralMap L g hg) ∧
    Function.Surjective (F.integralMap L g hg) ∧ IsOpenMap (F.integralMap L g hg) := by
  obtain ⟨_,v⟩ := (form_iff Y).mp u
  have ho := Q.source_open (π := operators Y) (σ := operators Z) g
    F.paired.left L.paired.left hs
  obtain ⟨r,s,hr,ht,_,_,e,_⟩ := Contragredient.smooth_split D.paired.left
    F.paired.left f hf hi v g hg hs ho h
  obtain ⟨ha,hb⟩ := F.integralMap_surjective L g hg hs
  exact ⟨D.integralMap_injective F f hf hi,D.integralMap_exact_of_split F L f hf g hg h
    r hr s ht e,hb,ha⟩

end IntegralModel
end BMSZ.Howe.SmoothTower
