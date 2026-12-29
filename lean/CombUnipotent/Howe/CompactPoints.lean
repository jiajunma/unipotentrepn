import CombUnipotent.Howe.SheetDensity
import CombUnipotent.AC.Annihilator
import CombUnipotent.Analysis.IntegralCompactKernel

/-!
# The compact preimage in a classical algebraic cover

The faithful pair of the matrix projection and the vacuum realizes the
real compact form as a compact topological group. No chosen topological
cover or extension of the vacuum to the real reductive group is used.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

open Topology

theorem real_compact_roots {K : Type} [TopologicalSpace K] [CompactSpace K]
    {p : K → ℂ} (h : Continuous p) :
    IsCompact {u : K × ℂ | u.2 ^ 2 = p u.1} := by
  obtain ⟨c,hc⟩ := isCompact_univ.bddAbove_image h.norm.continuousOn
  apply (isCompact_univ.prod (isCompact_closedBall (0:ℂ) (c+1))).of_isClosed_subset
    (isClosed_eq (continuous_snd.pow 2) (h.comp continuous_fst))
  rintro ⟨k,z⟩ he
  change z ^ 2 = p k at he
  refine ⟨Set.mem_univ _,mem_closedBall_zero_iff.mpr ?_⟩
  have hb : ‖p k‖ ≤ c := hc (Set.mem_image_of_mem _ (Set.mem_univ k))
  rw [← he,norm_pow] at hb
  nlinarith [sq_nonneg (‖z‖-1)]

variable (s)

def realPoint (k : s.realCompact) : Q.compactGroup × ℂ :=
  (s.compactProjection k,s.vacuum k.val)

variable {s}

theorem ClassicalCover.point_injective (h : ClassicalCover s) :
    Function.Injective (realPoint s) := by
  intro k l he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  exact Subtype.ext (h.faithful (Prod.ext (congrArg Subtype.val h₁) h₂))

theorem ClassicalCover.compact_points (h : ClassicalCover s)
    [TopologicalSpace Q.compactGroup] [CompactSpace Q.compactGroup]
    (hc : ∀ u : Coordinate V, Continuous fun k : Q.compactGroup ↦ u k.val.toLinearMap) :
    IsCompact (Set.range (realPoint s)) := by
  have hp (p : Poly V) : Continuous fun k : Q.compactGroup ↦ ev k.val.toLinearMap p :=
    PolynomialImage.continuous_eval _ (continuous_pi hc) p
  rcases h.sheets with ⟨p,he⟩ | ⟨c,hc,hv,_⟩
  · let f := fun k : Q.compactGroup ↦ (k,ev k.val.toLinearMap p)
    have hE : realPoint s = f ∘ s.compactProjection := by
      funext k
      exact Prod.ext rfl (he k.val).symm
    rw [hE,Set.range_comp,s.compact_surjective.range_eq]
    exact isCompact_univ.image (continuous_id.prodMk (hp p))
  · obtain ⟨p,he⟩ := h.square
    have hE : Set.range (realPoint s) =
        {u : Q.compactGroup × ℂ | u.2 ^ 2 = ev u.1.val.toLinearMap p} := by
      ext u
      constructor
      · rintro ⟨k,rfl⟩
        exact (he k.val).symm
      rintro (hu : u.2 ^ 2 = ev u.1.val.toLinearMap p)
      obtain ⟨k,hk⟩ := s.compact_surjective u.1
      have hu' : u.2 ^ 2 = s.vacuum k.val ^ 2 := by
        rw [hu,← hk]
        exact he _
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu' with e | e
      · exact ⟨k,Prod.ext hk e.symm⟩
      let g : s.realCompact := ⟨c,show s.rep c ∈ Q.compactGroup from hc.symm ▸ Q.compactGroup.one_mem⟩
      have hg : s.compactProjection g = 1 := Subtype.ext hc
      refine ⟨g*k,Prod.ext ?_ ?_⟩
      · change s.compactProjection (g*k) = u.1
        rw [map_mul,hg,one_mul,hk]
      · change s.vacuum (c*k.val) = u.2
        rw [map_mul,hv,neg_one_mul,e]
    rw [hE]
    exact real_compact_roots (hp p)

end BMSZ.AC
