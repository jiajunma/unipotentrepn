import CombUnipotent.Howe.ScalarFiltered
import CombUnipotent.Howe.RealDuality

/-!
# The scalar Howe graph on the appearing covers

Compose each joint map with the comparison in the oscillator variable.
The trivial source has the same vector space on the matrix quotient.
Surjectivity of the cover proves equivariance there.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair
open Analysis Analysis.SectionTen.InductionStep ClassicalGroup GoodCoinvariant

variable {S R : ClassicalGroup} (W : Standard R S)
  (P : SchrödingerPair R S.linearPart)
  (e : Model P.dim ≃L[ℂ] Model W.l)
  (he : ∀ g k x, e ((P.ω.atPoint (g,S.native.cover.proj k)).op x) = (W.Ω.atPoint (g,k)).op (e x))
  {Y : Action R.G}

def matrix_joint (f : (restricted W).Joint (scalar S) Y) :
    P.howePair.Joint (scalar S.linearPart) Y where
  B := {
    toFun := fun z ↦ (f.B z).comp e.toLinearEquiv.toLinearMap
    map_add' := fun x y ↦ LinearMap.ext fun w ↦
      congrArg (fun B : Model W.l →ₗ[ℂ] Y.V ↦ B (e w)) (map_add f.B x y)
    map_smul' := fun z x ↦ LinearMap.ext fun w ↦
      congrArg (fun B : Model W.l →ₗ[ℂ] Y.V ↦ B (e w)) (map_smul f.B z x) }
  continuous := f.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
  equivariant g h z w := by
    obtain ⟨k,rfl⟩ := S.native.cover.onto h
    exact (congrArg (f.B z) (he g k w)).trans (f.equivariant g k z (e w))

include he in
theorem matrix_nonzero (f : (restricted W).Joint (scalar S) Y) (hf : ∃ x w, f.B x w ≠ 0) :
    ∃ x w, (matrix_joint W P e he f).B x w ≠ 0 := by
  obtain ⟨x,w,hx⟩ := hf
  obtain ⟨u,rfl⟩ := e.surjective w
  exact ⟨x,u,hx⟩

include he in
theorem matrix_related (h : (restricted W).Related (scalar S) Y) :
    P.howePair.Related (scalar S.linearPart) Y := by
  obtain ⟨_,_,hy,sy,f,hf⟩ := h
  exact ⟨scalar_cw S.linear_cover,scalar_simple _,target_smooth W P e he Y hy,sy,
    matrix_joint W P e he f,matrix_nonzero W P e he f hf⟩

include he in
/-- Transfer the two uniqueness implications and the dimension bound to the
original scalar pair by a continuous equivalence on all oscillator vectors. -/
theorem howe_of_matrix : (restricted W).Howe := by
  constructor
  · intro X Y Z f g
    obtain rfl : X = scalar S := f.1
    exact P.howe.target (matrix_related W P e he f) (matrix_related W P e he g)
  · intro X U Y f g
    obtain rfl : X = scalar S := f.1
    obtain rfl : U = scalar S := g.1
    exact ⟨ContinuousLinearEquiv.refl ℂ _,fun _ _ ↦ rfl⟩
  intro X Y hx _ hy sy f g hf
  obtain rfl : X = scalar S := hx
  obtain ⟨z,hz⟩ := P.howe.multiplicity (scalar_cw S.linear_cover) (scalar_simple _)
    (target_smooth W P e he Y hy) sy (matrix_joint W P e he f) (matrix_joint W P e he g)
    (matrix_nonzero W P e he f hf)
  refine ⟨z,fun x w ↦ ?_⟩
  obtain ⟨v,rfl⟩ := e.surjective w
  exact hz x v

theorem restricted_howe (h : Appearing S.sig R.sig) : (restricted W).Howe := by
  obtain ⟨P,e,he⟩ := matrix_comparison W h
  exact howe_of_matrix W P e he

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair
