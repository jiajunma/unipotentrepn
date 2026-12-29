import CombUnipotent.AC.FrameGraph
import CombUnipotent.AC.TensorPrincipal
import CombUnipotent.AC.RelativeModel
import CombUnipotent.AC.TargetSymbols

/-! # Identification on the actual trace directions of an arbitrary good filtration -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open MvPolynomial Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

namespace Model

variable {M : HC s X} (F : HC.Filtration M)

/-- The relative generator upstairs is the diagonal operator before
symbol reduction. This uses the agreement part of the filtration. -/
theorem relative_axis
    (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
    (hs : ClassicalCover s) (i : δ) :
    (Z.relative M hv hs).act (d.axes i) = Z.tensorSource F.levels (d.linear i) := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul u x =>
    rw [d.axes_apply,Z.relative_lie,Z.tensorSource_apply F.levels M F.agrees]
    rfl
  | add _ _ a b => rw [map_add,map_add,a,b]

theorem relative_symbol (i : δ) (u : Pol ι ⊗[ℂ] F.levels.Gr) :
    let E := TensorSymbol.equiv F.levels (Z.tensorRaising F.levels)
    (Z.tensorSource_shift F.levels (d.linear i)).graded (E u) =
      E (d.graph F.levels.Gr i u) := by
  dsimp only
  induction u using TensorProduct.inductionOn with
  | tmul p z =>
    rw [d.graph_tmul]
    exact Z.tensorSource_symbol _ _ p z
  | add _ _ a b => simp only [map_add,a,b]

variable {xs : DualPart} {x : Module.End ℂ W} {q : Poly W}
  (h : DualPart.RegularDescent xs (finrank ℂ V))
  (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hx : x ∈ shape P xs) (hq : RankProduct xs x q)

include Z h he hx hq in
theorem top_graph_symbols (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ V)))
    (z : δ →₀ Pol ι ⊗[ℂ] F.levels.Gr)
    (hz : Graph.first (d.graph F.levels.Gr) z = 0) :
    ∃ n : ℕ, (algebraMap (Poly W) (Pol ι) q) ^ n • z ∈
      (Graph.second (d.graph F.levels.Gr)).range := by
  obtain ⟨_,hp⟩ := F.supported_of_bounded hb
  exact Z.top_scalar_cycles d h he hx hq (Symbols.on_slice F.agrees)
    (Symbols.support_of_power hp) z hz

include Z h he hx in
/-- One rank polynomial, chosen before the compatible filtration or
the cycle, works for every bounded source module. -/
theorem top_symbol_open :
    ∃ q : Poly W, RankProduct xs x q ∧ ev x q = 1 ∧
      ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X),
      M.bounded (DualPart.momentDescent xs (finrank ℂ V)) →
      ∀ (F : HC.Filtration M) (z : δ →₀ Pol ι ⊗[ℂ] F.levels.Gr),
        Graph.first (d.graph F.levels.Gr) z = 0 →
        ∃ n : ℕ, (algebraMap (Poly W) (Pol ι) q) ^ n • z ∈
          (Graph.second (d.graph F.levels.Gr)).range := by
  obtain ⟨q,hq,hu,_⟩ := rank_open hx
  refine ⟨q,hq,hu,?_⟩
  intro X _ _ M hb F z hz
  exact Z.top_graph_symbols d F h he hx hq hb z hz

end Model

end BMSZ.AC
