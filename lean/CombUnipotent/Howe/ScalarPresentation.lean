import CombUnipotent.Howe.ScalarCover
import CombUnipotent.Howe.ScalarRelations
import CombUnipotent.Analysis.NativeRallisLength

/-! # Comparing the scalar full lift on the cover and on its matrix group -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Symplectic Analysis.QuotientDual ClassicalGroup
open GoodCoinvariant InducedUnitary

attribute [local instance] Two.model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2

local instance (n : ℕ) : UniformContinuousConstSMul ℂ (Model n) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ (Model n)).uniformContinuous⟩

variable {S R : ClassicalGroup} (W : Standard R S)

theorem from_tensor (F : Action (R.G × S.G))
    (i : CompletedTensor ℂ (Model W.l) ≃L[ℂ] F.V)
    (hi : ∀ g h x u, i (pureTensor ((scalar S).act h x) ((oscillator W).act (g,h) u)) =
      F.act (g,h) (i (pureTensor x u)))
    (Y : Action R.G) (hy : F.Coinvariants Y) : (full W).Quotient Y := by
  let e := (unit (Model W.l)).symm.trans i
  have he (x : Model W.l) : e x = i (pureTensor (1:ℂ) x) := by
    change i ((unit (Model W.l)).symm x) = _
    congr 1
    apply (unit (Model W.l)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply,unit_pure,one_smul]
  apply coinvariants_quotient (F := oscillator W)
  refine cover_coinvariants (F := oscillator W) (A := F) (MonoidHom.id S.G) Function.surjective_id e ?_ hy
  intro g h x
  exact (he ((oscillator W).act (g,h) x)).trans
    ((hi g h (1:ℂ) x).trans (congrArg (F.act (g,h)) (he x).symm))

variable (P : SchrödingerPair R S.linearPart)
  (e : Model P.dim ≃L[ℂ] Model W.l)
  (he : ∀ g k x, e ((P.ω.atPoint (g,S.native.cover.proj k)).op x) = (W.Ω.atPoint (g,k)).op (e x))

include he

theorem matrix_coinvariants : P.howePair.W.Coinvariants (full W) :=
  cover_coinvariants (F := P.howePair.W) (A := oscillator W) S.native.cover.proj S.native.cover.onto e
    (fun g k x ↦ he g k x) (GoodCoinvariant.canonical (oscillator W))

theorem matrix_presentation :
    ∃ i : LiftSpace P.ω (operators (scalar S.linearPart)) ≃L[ℂ] (full W).V,
      ∀ g x, i (Symplectic.full P.ω (operators (scalar S.linearPart)) g x) =
        (full W).act g (i x) :=
  P.full_presentation (scalar S.linearPart) P.howePair.W (unit (Model P.dim))
    (tensor_equivariant P.standard) _ (matrix_coinvariants W P e he)

theorem full_smooth : full W ∈ (smoothCategory W.cover).cw :=
  P.howeClosure (scalar S.linearPart) (scalar_cw S.linear_cover) P.howePair.W
    ⟨unit (Model P.dim),tensor_equivariant P.standard⟩ _ (matrix_coinvariants W P e he)

theorem target_smooth (Y : Action R.G) (hY : Y ∈ target W) :
    Y ∈ (smoothCategory W.cover).cw :=
  smooth_quotient (d := W.cover) (full_smooth W P e he) hY.1

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.OrdinaryPair
