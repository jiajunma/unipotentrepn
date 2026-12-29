import CombUnipotent.Howe.PairColumns
import CombUnipotent.Howe.Harmonics
import CombUnipotent.Analysis.StarCompactRange

/-!
# Bilateral compact columns on every normalized real pair

Compact admissibility is given with inversion in the integrand.
Transport it through Haar inversion before using the oscillator columns
with the forward actions of both representations.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary Theory.GoodIntegral.OscillatorChoice.Rallis.Ladder
open Theory.GoodCoinvariant Symplectic BMSZ.Howe
open MeasureTheory OpenCell.Frechet QuotientDual

attribute [local instance] dk_compact dk_count dk_open dk_left dk_finite dk_right dk_inv
  Two.model_poly

variable {S A : ClassicalGroup} {d : A.CoverData}

theorem forward_average {X : Action A.G} (hx : CasselmanWallach d (operators X))
    {κ : A.native.K → ℂ} (hc : Continuous κ) (hf : FiniteKernel κ) :
    ∃ r : X.V →L[ℂ] X.V, FiniteDimensional ℂ (LinearMap.range r.toLinearMap) ∧
      ∀ x, Represents A.dk (fun k ↦ κ k • operators X k.val x) (r x) := by
  have := hx.poly
  have := hx.count
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have := hx.complete
  obtain ⟨r,hr⟩ := compact_average A.dk (T := fun k ↦ operators X k.val)
    hc (fun x ↦ (hx.strong x).comp continuous_subtypeVal)
  obtain ⟨U,hU,hu⟩ := hx.admissible _ (hc.comp continuous_inv) (StarExact.inverse_kernel hf)
  refine ⟨r,Submodule.finiteDimensional_of_le (S₂ := U) ?_,hr⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,he⟩ := hu x
  have hh : r x = y := by
    apply (hr x).unique
    intro L
    refine ⟨(hr x L).1,?_⟩
    rw [he]
    simp only [map_smul,smul_eq_mul]
    exact integral_inv_eq_self (fun k : A.native.K ↦ κ k * L (operators X k.val x)) A.dk
  exact hh.symm ▸ hy

namespace SchrödingerPair
variable {P : SchrödingerPair S A}

theorem Harmonics.bilateral_column (H : P.Harmonics) (d : ℕ) (v : H.space d) :
    ∃ C : P.howePair.Column (P.earlier d), C.bilateral ∧ C.v = v.val := by
  have := Submodule.finiteDimensional_of_le (H.inside d)
  obtain ⟨p,κ,hp,ht,hc,hf,he⟩ := compact_column A.dk P.sourceStrong (H.src d) v
    (grade P.dim) (fun _ ↦ inferInstance) P.gradeSource (dense P.dim)
    (Submodule.isClosed_topologicalClosure _) (H.first d v)
  obtain ⟨q,κ',hq,hs,hc',hf',he'⟩ := compact_column S.dk P.targetStrong (H.tgt d) v
    (grade P.dim) (fun _ ↦ inferInstance) P.gradeTarget (dense P.dim)
    (Submodule.isClosed_topologicalClosure _) (H.last d v)
  refine ⟨⟨v.val,p.toLinearMap,q.toLinearMap,hp,hq,ht,hs⟩,⟨?_,?_⟩,rfl⟩
  · intro X hx
    change CasselmanWallach P.source (operators X) at hx
    have := hx.poly
    obtain ⟨r,hr,hr'⟩ := forward_average hx hc hf
    refine ⟨r,hr,fun x w ↦ ?_⟩
    exact orbit_pair (κ := κ) (μ := A.dk) (fun k : A.native.K ↦ k.val)
      (fun h ↦ X.act h x) (fun h ↦ (P.ω.atPoint (1,h)).op w) (hr' x) (he w)
  intro Y hy
  change CasselmanWallach P.target (operators Y) at hy
  have := hy.poly
  obtain ⟨r,hr,hr'⟩ := forward_average hy hc' hf'
  refine ⟨r,hr,fun y w ↦ ?_⟩
  exact orbit_pair (κ := κ') (μ := S.dk) (fun k : S.native.K ↦ k.val)
    (fun g ↦ Y.act g y) (fun g ↦ (P.ω.atPoint (g,1)).op w) (hr' y) (he' w)

theorem bilateral_degrees (P : SchrödingerPair S A) : Nonempty P.howePair.BilateralDegrees := by
  obtain ⟨H⟩ := P.harmonics
  exact ⟨⟨grade P.dim,dense P.dim,fun d ↦ (H.span d).trans <|
    Submodule.topologicalClosure_mono <| sup_le_sup_left
      (fun v hv ↦ Submodule.subset_span (H.bilateral_column d ⟨v,hv⟩)) _⟩⟩

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
