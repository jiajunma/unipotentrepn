import CombUnipotent.Theory.GoodParameterZero

/-! # The initial representations from the smooth category -/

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

variable {S : Stage} {T : Tower} {A : Atlas T} {C : Charts T}
  {s : Kind} {z : Signs}

theorem line (a : SmoothCategory A C) (u : Position C S s z) (χ : UnitaryCharacter S.G) :
    ∃ (X : Smooth S) (v : Line X), v.character = χ := by
  obtain ⟨X,_,i,e⟩ := a.presentation u _ (a.lines u χ)
  refine ⟨X,⟨i.e,χ,?_⟩,rfl⟩
  intro g x
  have h := i.comm g x
  rw [e] at h
  refine h.trans ?_
  let w : ℂ := i.e x
  change χ.val (u.group.symm (u.group g)) * w = χ.val g * w
  rw [u.group.symm_apply_apply]

/-- The two signs in dimension one in type B and the genuine sign
in the metaplectic case follow from the compact covering data. -/
theorem initial (a : SmoothCategory A C) (u : Position C S s z)
    (d : S.toClassicalGroup.CoverData) (h : S.rows = []) :
    ∃ (X : Smooth S) (v : Line X), v.Correct := by
  by_cases hm : S.sig.kind = .M
  · have hd : S.sig.dim = 0 := by
      have hs := S.dimension
      rw [h,List.sum_nil,hm,show Kind.M.shift = 0 by rfl] at hs
      simpa using hs
    obtain ⟨X,v,e⟩ := line a u (genuine d hd hm)
    refine ⟨X,v,fun hb ↦ False.elim (by simp [hm] at hb),?_,fun hn ↦ False.elim (hn hm)⟩
    intro _ g _ hn
    rw [e]
    exact sign d hd hm g hn
  by_cases hb : S.sig.kind = .B ∧ S.sig.p = 0
  · obtain ⟨X,v,e⟩ := line a u (FinalTwist.determinant S)
    refine ⟨X,v,?_,fun he ↦ False.elim (hm he),fun _ he ↦ False.elim (he hb.1 hb.2)⟩
    intro _ _ g
    rw [e]
    rfl
  obtain ⟨X,v,e⟩ := line a u (UnitaryCharacter.trivial S.G)
  refine ⟨X,v,fun he hz ↦ False.elim (hb ⟨he,hz⟩),fun he ↦ False.elim (hm he),?_⟩
  intro _ _ g
  rw [e]
  rfl

namespace Catalog

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered D)

theorem seed (a : SmoothCategory (M.representatives r.stable) (b.charts r))
    (p : Paint []) : ∃ (X : Smooth (b.stages.obj p)) (v : Line X), v.Correct :=
  initial a (S := b.stages.obj p) (s := p.kind) (z := p.sign)
    ⟨⟨parameter p,rfl⟩,(b.stages.labels p).kind,(b.stages.labels p).sign⟩ (b.covers p) rfl

end Catalog

end BMSZ.Theory.GoodParameter
