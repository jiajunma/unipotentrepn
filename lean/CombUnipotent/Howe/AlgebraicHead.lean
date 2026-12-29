import CombUnipotent.Howe.AlgebraicMaximal
import CombUnipotent.Howe.AlgebraicDescent
import CombUnipotent.Howe.HoweOfColumns
import CombUnipotent.Howe.FullAscending

/-!
# The head of a full algebraic quotient from the graph property

An intertwining isomorphism of two simple quotient targets identifies
their quotient maps on all polynomial classes. Equality of kernels,
together with the ascending chain condition, gives the maximal submodule.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable (Z : Model s t α β b) {M : HC s X} {T : HC t (Z.Full M)}

theorem simple_kernel_unique (h : Z.AlgebraicHowe) (hm : M.Irreducible)
    (hr : Z.Realizes M T) {U W : T.Parts} (hu : U.val ≠ ⊤) (hw : W.val ≠ ⊤)
    (hu' : (HC.quotient U.prop).Irreducible)
    (hw' : (HC.quotient W.prop).Irreducible) : U = W := by
  let E := Z.joint_equiv M hr (HC.quotient U.prop)
  let F := Z.joint_equiv M hr (HC.quotient W.prop)
  obtain ⟨e,_,he⟩ := h.2.1 _ _ _ M _ _ hm hu' hw' (E (HC.quotientArrow U))
    (F (HC.quotientArrow W)) ((map_ne_zero_iff E E.injective).mpr (HC.quotientArrow_ne hu))
    ((map_ne_zero_iff F F.injective).mpr (HC.quotientArrow_ne hw))
  have eq : e.toLinearMap.comp U.val.mkQ = W.val.mkQ :=
    Z.on_classes M fun p x ↦ he p x
  apply Subtype.ext
  ext z
  have hz : e (U.val.mkQ z) = W.val.mkQ z := DFunLike.congr_fun eq z
  rw [← Submodule.ker_mkQ (p := U.val),← Submodule.ker_mkQ (p := W.val)]
  rw [LinearMap.mem_ker,LinearMap.mem_ker,← hz,map_eq_zero_iff _ e.injective]

theorem algebraic_head_of_howe (h : Z.AlgebraicHowe) (hs : Sheet s)
    (hm : M.Irreducible) (hr : Z.Realizes M T) :
    Subsingleton (Z.Full M) ∨
      ∃! U : T.Parts, U.val ≠ ⊤ ∧ (HC.quotient U.prop).Irreducible ∧
        ∀ L : T.Parts, L.val ≠ ⊤ → L ≤ U := by
  rcases subsingleton_or_nontrivial (Z.Full M) with h₀|h₀
  · exact Or.inl h₀
  have ha := Z.ascending hs X M hm.length T hr
  obtain ⟨U,_,hu,hi⟩ := HC.maximal_above ha ⟨⊥,T.bottom⟩ bot_ne_top
  have hg (L : T.Parts) (hl : L.val ≠ ⊤) : L ≤ U := by
    obtain ⟨W,hw,hp,hq⟩ := HC.maximal_above ha L hl
    exact hw.trans (Z.simple_kernel_unique h hm hr hp hu hq hi).le
  exact Or.inr ⟨U,⟨hu,hi,hg⟩,fun L hl ↦ le_antisymm (hg L hl.1) (hl.2.2 U hu)⟩

end BMSZ.AC.Model
