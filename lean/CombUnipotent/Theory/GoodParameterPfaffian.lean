import CombUnipotent.Theory.GoodParameterEquations

/-! # No nilpotent Pfaffian on an irreducible smooth representative -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

open Analysis.SectionTen Annihilator

variable {D : LocalData} {S : Stage} (P : Central.Parameters D S)
  (A : P.Action) (w : P.χ P.F.w = 0)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [BaireSpace E]
  {t : S.G →* (E →L[ℂ] E)} {d : S.R →ₐ[ℂ] Module.End ℂ E}

include A w in
theorem kills_pfaffian (c : Compatible S.dirs t d)
    (hi : Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap))
    (h : Infinitesimal d S.center.incl (S.center.character S.rows)) :
    P.F.w.val ∈ ideal d := by
  have : SeparatingDual ℂ E := Moment.separating
  refine square_zero c.derived hi _ (pfaffian_squared P w h) ?_
  intro g x hx
  have hv := (A.adj g).intertwine c P.F.w.val x
  rw [hx,map_zero,A.pfaffian,map_smul,LinearMap.smul_apply] at hv
  exact (smul_eq_zero.mp hv.symm).resolve_left
    (left_ne_zero_of_mul_eq_one (FinalTwist.square S g))

variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
  {u : Position C S s z} {x : T.A}

include A w in
/-- The two central-character tests coincide on the given ordinary
irreducibles, including the disconnected groups. -/
theorem central (q : u.Regular x) (hi : T.Irr s z x) :
    Infinitesimal q.d S.center.incl (S.center.character S.rows) ↔
      Infinitesimal q.d (Subalgebra.center ℂ S.R).val P.χ := by
  let : UniformSpace (T.rep s z x).V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup (T.rep s z x).V := isUniformAddGroup_of_addCommGroup
  have := q.complete
  have := q.poly
  have := q.count
  have := Analysis.OpenCell.frechet_baire (T.rep s z x).V
  exact ⟨fun h ↦ full_of_pfaffian P w h (kills_pfaffian P A w q.derived
    (Position.simple (u := u) hi) h), fixed_of_full P⟩

end BMSZ.Theory.GoodParameter
