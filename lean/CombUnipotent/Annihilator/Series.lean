import CombUnipotent.Annihilator.RightSymbol
import CombUnipotent.Annihilator.Blocks

/-!
# Annihilator varieties of finite length objects

One has to control the whole extension, since a product of annihilators
can be smaller than their intersection.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module BMSZ.Theory.MixedBound MvPolynomial
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open scoped Classical Pointwise

variable {R 𝔤 I : Type} [Ring R] [Algebra ℂ R] [AddCommGroup 𝔤] [Module ℂ 𝔤]
  {M : Fibre R} {N : I → Fibre R} {l : List I}

namespace PBW
variable (P : PBW 𝔤 R) {A B C : TwoSidedIdeal R}

theorem variety_mul (prod : ∀ x ∈ A, ∀ y ∈ B, x * y ∈ C) :
    P.variety C ⊆ P.variety A ∪ P.variety B := by
  rintro ξ ⟨f,hf,h⟩
  by_cases ha : ∀ p : Poly P.filt.V,
      p • identity_symbol P.filt ∈ graded_ideal P.filt A.asIdeal →
      eval (f.comp (coordinates P.filt).choose) p = 0
  · exact Or.inl ⟨f,hf,ha⟩
  push Not at ha
  obtain ⟨p,hp,hne⟩ := ha
  refine Or.inr ⟨f,hf,fun q hq ↦ ?_⟩
  have he := h _ (RightSymbol.product P.filt prod hp hq)
  rw [map_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hne

theorem variety_unit (h : (1 : R) ∈ A) : P.variety A = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ξ ⟨_,_,e⟩
  have ht : A = ⊤ := top_unique fun x _ ↦ by simpa using A.mul_mem_left x 1 h
  have he : (1 : Poly P.filt.V) • identity_symbol P.filt ∈ graded_ideal P.filt A.asIdeal := by
    rw [one_smul,ht]
    exact ⟨(filtration P.filt).pureSection 1 (identity_term P.filt),
      fun _ ↦ TwoSidedIdeal.mem_top R,rfl⟩
  exact one_ne_zero ((map_one _).symm.trans (e _ he))

omit [Algebra ℂ R] in
/-- Absorb the two-sided span on the right before passing to symbols. -/
theorem absorb (S : Set R) (h : (A : Set R) * S ⊆ C) :
    ∀ x ∈ A, ∀ y ∈ TwoSidedIdeal.span S, x * y ∈ C := by
  suffices ∀ y ∈ TwoSidedIdeal.span S, ∀ x ∈ A, x * y ∈ C from
    fun x hx y hy ↦ this y hy x hx
  intro y hy
  induction hy using TwoSidedIdeal.span_induction with
  | mem y hy => exact fun x hx ↦ h (Set.mem_mul.mpr ⟨x,hx,y,hy,rfl⟩)
  | zero => exact fun x hx ↦ by rw [mul_zero]; exact C.zero_mem
  | add y z _ _ u v => exact fun x hx ↦ by rw [mul_add]; exact C.add_mem (u _ hx) (v _ hx)
  | neg y _ u => exact fun x hx ↦ by rw [mul_neg]; exact C.neg_mem (u _ hx)
  | left_absorb a y _ u =>
    exact fun x hx ↦ by rw [← mul_assoc]; exact u _ (A.mul_mem_right _ _ hx)
  | right_absorb a y _ u =>
    exact fun x hx ↦ by rw [← mul_assoc]; exact C.mul_mem_right _ _ (u _ hx)

theorem variety_product (L : List (TwoSidedIdeal R)) {ξ : Dual ℂ 𝔤}
    (h : ξ ∈ P.variety (Wall.product L)) : ∃ J ∈ L, ξ ∈ P.variety J := by
  induction L with
  | nil =>
    have he : (1 : R) ∈ Wall.product [] :=
      TwoSidedIdeal.subset_span (Set.mem_one.mpr rfl)
    rw [P.variety_unit he] at h
    exact h.elim
  | cons J L ih =>
    have he : (J : Set R) * (L.map fun K : TwoSidedIdeal R ↦ (K : Set R)).prod ⊆
        (Wall.product (J :: L) : Set R) := fun _ h ↦ TwoSidedIdeal.subset_span h
    rcases P.variety_mul (absorb _ he) h with hJ | hL
    · exact ⟨J,List.mem_cons_self,hJ⟩
    obtain ⟨K,hK,hx⟩ := ih hL
    exact ⟨K,List.mem_cons_of_mem _ hK,hx⟩

theorem series (s : Series M N ⊤ l) (ξ : Dual ℂ 𝔤) :
    ξ ∈ P.av M ↔ ∃ i ∈ l, ξ ∈ P.av (N i) := by
  constructor
  · intro h
    obtain ⟨_,hJ,hx⟩ := P.variety_product _ (P.antitone s.layers.ann h)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hJ
    exact ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact P.antitone (s.lower i hi) hx

theorem series_iff (s : Series M N ⊤ l) (S : Set (Dual ℂ 𝔤)) :
    P.av M ⊆ S ↔ ∀ i ∈ l, P.av (N i) ⊆ S := by
  refine ⟨fun h i hi ↦ (P.antitone (s.lower i hi)).trans h,fun h ξ he ↦ ?_⟩
  obtain ⟨i,hi,hx⟩ := (P.series s ξ).mp he
  exact h _ hi hx

/-- Membership in the span can be tested on the object itself. -/
theorem class_iff (s : Series M N ⊤ l) (S : Set (Dual ℂ 𝔤)) :
    classOf l ∈ basal (irrBasis I) {i | P.av (N i) ⊆ S} ↔ P.av M ⊆ S := by
  rw [P.series_iff s]
  refine ⟨fun h i hi ↦ (in_basal _ _ _).mp h i ?_,fun h ↦
    classOf_mem _ _ fun i hi ↦ basic _ (h i hi)⟩
  rw [classOf,counted,Nat.cast_ne_zero,← Nat.pos_iff_ne_zero,List.count_pos_iff]
  exact hi

end PBW

end BMSZ.Counting.Continuation.AV
