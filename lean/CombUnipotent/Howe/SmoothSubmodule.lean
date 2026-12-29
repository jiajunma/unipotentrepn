import CombUnipotent.Howe.InjectiveLength
import CombUnipotent.Analysis.IntegralTenHowe
import CombUnipotent.Theory.ClosedSubquotient
/-! # Closed subrepresentations in the smooth tower -/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Theory.GoodIntegral.OscillatorChoice.Rallis
open Analysis.StarExact (restricted)
open Analysis.Symplectic.RadialGrowth

variable {G : Type} [Group G]

theorem maximal_exists {E : Type} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] {π : G →* (E →L[ℂ] E)} (h : ACC π) [Nontrivial E] :
    ∃ N : Invariant π, MaximalIn (whole π) N := by
  let T : Invariant π := ⟨⊥,by simp,
    fun _ x hx ↦ by rw [show x = 0 from hx,map_zero]; exact Submodule.zero_mem _⟩
  obtain ⟨N,_,hN⟩ := maximal_in h (show T < whole π from
    (show (⊥ : Submodule ℂ E) < ⊤ from bot_lt_top))
  exact ⟨N,hN⟩

variable {S : ClassicalGroup} {d : S.CoverData} {X : Action S.G} (N : Invariant (operators X))

theorem growth_sub (a : SmoothModerate S (operators X)) :
    Uniform (weight S.native.coord) (restricted (operators X) N.val N.prop.2) := by
  have := a.poly
  intro p hp
  obtain ⟨q,hq,hp'⟩ := Seminorm.exists_le_comp_of_isInducing (f := N.val.subtype) hp
    (show Topology.IsInducing (N.val.subtype : N.val → X.V) from
      Topology.IsInducing.subtypeVal)
  obtain ⟨k,r,hr,h⟩ := a.growth q hq
  exact ⟨k,r.comp N.val.subtype,hr.comp continuous_subtypeVal,
    fun g x ↦ (hp' _).trans (h g x.val)⟩

theorem moderate_sub (a : SmoothModerate S (operators X)) :
    SmoothModerate S (restricted (operators X) N.val N.prop.2) := by
  have := a.poly
  have f : CW.Frechet X.V := ⟨a.separated,a.count,a.poly,a.complete⟩
  have b := f.sub N.val N.prop.1
  refine ⟨b.poly,b.t2,b.first,b.complete,?_,?_,growth_sub N a⟩
  · intro x
    exact (a.strong x.val).subtype_mk (fun g ↦ N.prop.2 g _ x.prop)
  intro p hp x L
  obtain ⟨u,hu⟩ := StrongDual.exists_extension N.val L
  have e (t : ℝ) :
      L (restricted (operators X) N.val N.prop.2 (p t) x) = u (operators X (p t) x.val) :=
    (hu (restricted (operators X) N.val N.prop.2 (p t) x)).symm
  simp only [e]
  exact a.smooth p hp x.val u

theorem smooth_sub (a : CasselmanWallach d (operators X)) :
    CasselmanWallach d (operators (CW.Images.cut X N.val N.prop.2)) :=
  Scale.injective_length (moderate_sub N a.toSmoothModerate) a N.val.subtypeL
    (fun _ _ h ↦ Subtype.ext h) (fun _ _ ↦ rfl)

theorem proper_max (h : MaximalIn (whole (operators X)) N) : CW.Images.ProperMax X N.val := by
  refine ⟨h.1,fun M hm hlt ↦ ?_⟩
  by_contra hn
  let U : Invariant (operators X) := ⟨M,hm⟩
  exact hlt.ne (congrArg Subtype.val (h.2 U hlt.le (proper_iff.mpr hn))).symm

end BMSZ.Howe.SmoothTower
