import CombUnipotent.Howe.AlgebraicGeneration
import CombUnipotent.Analysis.IntegralTenSchur

/-!
# Transporting the compact averages to both tensor variables

Both operators are computed on the same real compact inverse images
as the polynomial actions. A source operator transports by inversion.
A target operator transports in the forward direction.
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

open Analysis.SectionTen.HarishChandra MeasureTheory Orbits

variable (Z : Model s t α β b) {L : Submodule ℂ (Pol ι)} (v : Pol ι)

theorem source_transport (hs : ClassicalCover s) (D : Submodule ℂ (Pol ι))
    (h : ∀ U, Z.ByTarget U → L ≤ U → v ∈ U → Orbits.Generates Z.sourceReal D v U) :
    ∃ F : End ℂ (Pol ι), F v = v ∧
      (∀ U, Z.ByTarget U → L ≤ U → v ∈ U → ∀ p, F p ∈ U) ∧
      ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X), ∃ e : End ℂ X, ∀ p x,
        (F p,e x) ∈ Submodule.span ℂ (Set.range fun g ↦ (a g p,M.K g⁻¹ x)) := by
  obtain ⟨_,_,_,_,_,hc⟩ := hs.topology
  letI := borel s.realCompact
  have : BorelSpace s.realCompact := ⟨rfl⟩
  let dk : Measure s.realCompact := Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure dk := ⟨Measure.haarMeasure_self⟩
  have := Analysis.SectionTen.InductionStep.compact_right dk
  have hr : LocallyFinite Z.sourceReal := (Z.source_rational hs).local_action hc
  have : FiniteDimensional ℂ (orbit Z.sourceReal v) := (Z.source_rational hs).compact_orbits v
  obtain ⟨B,hB⟩ := exists_column dk hr v
  refine ⟨column dk hr B v,hB,fun U hu hl hv ↦
    column_mem Z.sourceReal D v U dk hr Z.source_grade B (h U hu hl hv),?_⟩
  intro X _ _ M
  have hm : LocallyFinite M.onCompact := M.reg.local_action hc
  refine ⟨weighted dk hm.inverse (inverse_test hr B v),fun p x ↦ ?_⟩
  refine Submodule.span_mono ?_ (weighted_pair dk hr (inverse_test hr B v) hm.inverse p x)
  rintro _ ⟨k,rfl⟩
  exact ⟨k.val,rfl⟩

theorem target_transport (ht : ClassicalCover t) (D : Submodule ℂ (Pol ι))
    (h : ∀ U, Z.BySource U → L ≤ U → v ∈ U → Orbits.Generates Z.targetReal D v U) :
    ∃ F : End ℂ (Pol ι), F v = v ∧
      (∀ U, Z.BySource U → L ≤ U → v ∈ U → ∀ p, F p ∈ U) ∧
      ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (N : HC t Y), ∃ e : End ℂ Y, ∀ p y,
        (F p,e y) ∈ Submodule.span ℂ (Set.range fun k ↦ (b.move k p,N.K k y)) := by
  obtain ⟨_,_,_,_,_,hc⟩ := ht.topology
  letI := borel t.realCompact
  have : BorelSpace t.realCompact := ⟨rfl⟩
  let dk : Measure t.realCompact := Measure.haarMeasure ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have : IsProbabilityMeasure dk := ⟨Measure.haarMeasure_self⟩
  have := Analysis.SectionTen.InductionStep.compact_right dk
  have hr : LocallyFinite Z.targetReal := (Z.polynomial_rational ht).local_action hc
  have : FiniteDimensional ℂ (orbit Z.targetReal v) := (Z.polynomial_rational ht).compact_orbits v
  obtain ⟨B,hB⟩ := exists_column dk hr v
  refine ⟨column dk hr B v,hB,fun U hu hl hv ↦
    column_mem Z.targetReal D v U dk hr Z.target_grade B (h U hu hl hv),?_⟩
  intro Y _ _ N
  have hn : LocallyFinite N.onCompact := N.reg.local_action hc
  refine ⟨weighted dk hn (inverse_test hr B v),fun p y ↦ ?_⟩
  refine Submodule.span_mono ?_ (weighted_pair dk hr (inverse_test hr B v) hn p y)
  rintro _ ⟨k,rfl⟩
  exact ⟨k.val,rfl⟩

theorem columns_of_harmonics (hs : ClassicalCover s) (ht : ClassicalCover t)
    (h : Z.AlgebraicHarmonics) : Z.AlgebraicColumns := by
  intro L ha hb hl
  obtain ⟨d,hd,hn⟩ := first_surviving hl
  obtain ⟨J,_,_,hj⟩ := h d L ha hb hd
  have he : ¬ J.space ≤ L := fun le ↦ hn (J.covers.trans (sup_le le_rfl le))
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp he
  obtain ⟨A,hA,ha',hs'⟩ := Z.source_transport (L := L) v hs J.space
    fun U hu hi hz ↦ (hj ⟨v,hv⟩ U hi hz).1 hu
  obtain ⟨B,hB,hb',ht'⟩ := Z.target_transport (L := L) v ht J.space
    fun U hu hi hz ↦ (hj ⟨v,hv⟩ U hi hz).2 hu
  exact ⟨v,hv',A,B,hA,hB,ha',hb',hs',ht'⟩

end BMSZ.AC.Model
