import CombUnipotent.Analysis.SpFourAxis
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # The continuous proper coordinate map on the hyperbolic quaternionic group -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Real Topology Set
open QFour (E fstVec)

theorem sorted_closed : IsClosed {t | Sorted t} :=
  (isClosed_le (continuous_apply 1) (continuous_apply 0)).inter
    (isClosed_le continuous_const (continuous_apply 1))

theorem compact_preimage {S : Set (Coord 2)} (hs : IsCompact S) :
    IsCompact (coord ⁻¹' S) := by
  let f (p : K × Coord 2 × K) := p.1.val * a p.2.1 * p.2.2.val
  have hf : Continuous f := (continuous_subtypeVal.comp continuous_fst |>.mul
    (a_cont.comp (continuous_fst.comp continuous_snd))).mul
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  let B : Set (K × Coord 2 × K) := univ ×ˢ (S ∩ {t | Sorted t}) ×ˢ univ
  have hb : IsCompact B := isCompact_univ.prod ((hs.inter_right sorted_closed).prod isCompact_univ)
  have he : coord ⁻¹' S = f '' B := by
    ext g
    constructor
    · intro hg
      obtain ⟨k,l,he⟩ := kak g
      exact ⟨(k,coord g,l),⟨mem_univ _,⟨hg,sorted g⟩,mem_univ _⟩,he.symm⟩
    · rintro ⟨⟨k,t,l⟩,⟨_,⟨ht,hs⟩,_⟩,rfl⟩
      change coord (k.val * a t * l.val) ∈ S
      rwa [coord_compact,coord_a hs]
  rw [he]
  exact hb.image hf

def test (p : G × K) := dot (act (p.1 * p.2.val) E) (act (p.1 * p.2.val) E)

theorem test_cont : Continuous test := by
  have hh : Continuous (fun p : G × K ↦ (p.1 * p.2.val,E)) :=
    (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd)).prodMk continuous_const
  have h₁ := act_cont.comp hh
  have h₂ := datum.energy_cont.comp h₁
  exact h₂

theorem test_max (g : G) : ∃ l : K, coord g 0 ≤ test (g,l) := by
  obtain ⟨k,l,he⟩ := kak g
  refine ⟨l⁻¹,?_⟩
  have hi : test (g,l⁻¹) = exp (coord g 0 + coord g 0) := by
    have ha (t : Coord 2) : act (a t) E = exp (t 0) • E := by simp [act_a,E,fstVec]
    change dot (act (g * (l⁻¹ : K).val) E) (act (g * (l⁻¹ : K).val) E) = _
    conv_lhs => rw [he,Subgroup.coe_inv,mul_inv_cancel_right,act_mul,dot_compact,ha]
    change datum.dot (exp (coord g 0) • E) (exp (coord g 0) • E) = _
    rw [datum.dot_smul,dot_E,mul_one,pow_two,← exp_add]
  linarith [add_one_le_exp (coord g 0 + coord g 0),coord_nonneg g 0]

theorem coord_bound {T : Set G} (ht : IsCompact T) :
    ∃ B : ℝ, ∀ g ∈ T, coord g ∈ Icc 0 (fun _ ↦ B) := by
  obtain ⟨B,hB⟩ := ((ht.prod (isCompact_univ (X := K))).image test_cont).bddAbove
  refine ⟨B,fun g hg ↦ ⟨coord_nonneg g,?_⟩⟩
  obtain ⟨l,he⟩ := test_max g
  have hi : test (g,l) ≤ B :=
    hB (Set.mem_image_of_mem test (show (g,l) ∈ T ×ˢ univ from ⟨hg,mem_univ _⟩))
  have he₀ := he.trans hi
  intro i
  fin_cases i
  · exact he₀
  · exact (coord_order g).trans he₀

theorem coord_cont : Continuous coord := by
  refine continuous_iff_continuousAt.mpr fun g ↦ ?_
  obtain ⟨T,ht,hm⟩ := exists_compact_mem_nhds g
  suffices ContinuousOn coord T from this.continuousAt hm
  obtain ⟨B,hB⟩ := coord_bound ht
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_isClosed]
  intro S hS
  have he : T.domRestrict coord ⁻¹' S =
      Subtype.val ⁻¹' (coord ⁻¹' (Icc 0 (fun _ ↦ B) ∩ S)) := by
    ext x
    exact ⟨fun h ↦ ⟨hB x.val x.property,h⟩,fun h ↦ h.2⟩
  rw [he]
  exact (compact_preimage (isCompact_Icc.inter_right hS)).isClosed.preimage continuous_subtypeVal

theorem coord_proper : IsProperMap coord :=
  isProperMap_iff_isCompact_preimage.mpr ⟨coord_cont,fun _ ↦ compact_preimage⟩

end BMSZ.Analysis.Principal.Model.SpFour
