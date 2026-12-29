import CombUnipotent.Annihilator.ProjectionDimension
import CombUnipotent.Annihilator.CoordinateDimension

/-! # Degree one contains only the Lie algebra directions and scalars -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.PBW
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Module MvPolynomial
open scoped Classical Pointwise

variable {R E : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
    (P : PBW E R) (I : TwoSidedIdeal R)

/-- Every redundant coordinate restricts to a single direction on the
dual space. This holds simultaneously for all two-sided quotients. -/
theorem represents (a : P.filt.V) :
    ∃ x : E, ∀ J : TwoSidedIdeal R, ∀ l : Dual ℂ P.filt.V,
      ⇑(l.comp (coordinates P.filt).choose) ∈ zeroes P.filt J → l a = l (P.gen x) := by
  let o : P.filt.V := ⟨1, Submodule.one_le.mp P.filt.unit⟩
  let U := LinearMap.range P.gen ⊔ ℂ ∙ o
  have h : P.filt.V ≤ U.map P.filt.V.subtype := by
    refine P.span.le.trans (Submodule.span_le.mpr ?_)
    rintro _ (rfl|⟨x,rfl⟩)
    · exact ⟨o,Submodule.mem_sup_right (Submodule.mem_span_singleton_self _),rfl⟩
    exact ⟨P.gen x,Submodule.mem_sup_left (LinearMap.mem_range_self P.gen x),rfl⟩
  obtain ⟨b,hb,he⟩ := h a.prop
  have ha : b = a := Subtype.ext he
  subst b
  obtain ⟨_,⟨x,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨x,fun J l hl ↦ by rw [map_add,map_smul,P.kills_one l hl o rfl,smul_zero,add_zero]⟩

theorem projection_of_dominant {k : ℕ} (a : Fin k → Coordinate P.filt.V)
    (h : Dominant P.filt I a) :
    ∃ b : Fin k → E, DualSpace.Dense (P.variety I) b := by
  choose b hb using fun i ↦ P.represents ((coordinates P.filt).choose (a i))
  refine ⟨b,fun p hp ↦ h p ?_⟩
  intro y hy
  obtain ⟨l,rfl⟩ := P.descends y hy
  have he : (l.comp (coordinates P.filt).choose) ∘ a = (l.comp P.gen) ∘ b :=
    funext fun i ↦ hb i I l hy
  rw [he]
  exact hp _ ((P.zeroes_iff I _).mpr ⟨l,rfl,hy⟩)

theorem dominant_of_projection {k : ℕ} (b : Fin k → E)
    (h : DualSpace.Dense (P.variety I) b) :
    ∃ a : Fin k → Coordinate P.filt.V, Dominant P.filt I a := by
  choose a ha using fun i ↦ (coordinates P.filt).choose_spec (P.gen (b i))
  refine ⟨a,fun p hp ↦ h p ?_⟩
  intro ξ hξ
  obtain ⟨l,rfl,hl⟩ := (P.zeroes_iff I ξ).mp hξ
  have he : (l.comp (coordinates P.filt).choose) ∘ a = (l.comp P.gen) ∘ b :=
    funext fun i ↦ congrArg l (ha i)
  rw [← he]
  exact hp _ hl

theorem dimension_iff (k : ℕ) :
    DualSpace.AtMost (P.variety I) k ↔ P.dimension I ≤ k := by
  rw [P.dimension_le,growth_iff_dimension P.filt I]
  constructor
  · intro h n a ha
    obtain ⟨b,hb⟩ := P.projection_of_dominant I a ha
    exact h _ b hb
  intro h n b hb
  obtain ⟨a,ha⟩ := P.dominant_of_projection I b hb
  exact h _ a ha

theorem dimension_eq : DualSpace.Dimension (P.variety I) (P.dimension I) := by
  refine ⟨(P.dimension_iff I _).mpr le_rfl,?_⟩
  rintro ⟨k,hk,h⟩
  exact hk.not_ge ((P.dimension_iff I _).mp h)

theorem dim_variety [FiniteDimensional ℂ E] :
    DualSpace.dim (P.variety I) = P.dimension I :=
  (DualSpace.dim_spec _).unique (P.dimension_eq I)

end BMSZ.Counting.Continuation.AV.PBW
