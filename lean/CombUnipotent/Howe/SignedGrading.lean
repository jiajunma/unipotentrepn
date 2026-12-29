import CombUnipotent.Howe.RecordedRow
import CombUnipotent.Howe.SignRows

/-!
# Sign characters on the graded module of a row

The same filtration works in the two normalizations. On each graded
piece the real compact action is multiplied by precisely the character
used on the original module.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Orbit Orbit.MYD ClassicalSpace ClassicalSpace.PolarOrbit _root_.ILS
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized Cayley.KS
open Analysis.Symplectic Cycle Cycle.Stabilizer Cycle.Stabilizer.SquareRoot
open _root_.ACResult
open scoped Classical Fibres

variable {S : ClassicalGroup} {xs : DualPart} {w : MarkedCycle} {d : S.CoverData}
  {X : Type} [AddCommGroup X] [Module ℂ X] {m n : ℤ}
  {M : HC (cover S.space S.sig.kind m) X} {N : HC (cover S.space S.sig.kind n) X}
  {χ : UnitaryCharacter S.G}

theorem Signed.grading (h : Signed d χ M N) (ht : ClassicalCover (cover S.space S.sig.kind n))
    (F : Filtration M) :
    ∃ g : Good F.levels N.K, (∀ u, F.levels.act u = N.D (direction S.space u)) ∧
      g.graded ∘ ClassicalLift.compactLift d.standard.line =
      Characters.scale (fun k : S.native.K ↦ χ.val k.val)
        (F.good.graded ∘ ClassicalLift.compactLift d.standard.line) := by
  have g : Good F.levels N.K := by
    refine ⟨F.good.finite,F.good.exhaustive,?_,F.good.eventual⟩
    intro z i x hx
    refine N.reg.stable ht.sheets ?_ z x hx
    intro u y hy
    obtain ⟨k,hk⟩ := lift_onto d n u
    rw [← hk,h.compact_apply]
    exact (F.levels.space i).smul_mem _ (F.good.stable _ i y hy)
  refine ⟨g,fun u ↦ (F.agrees u).trans (by rw [h.lie]),?_⟩
  funext k
  apply AddMonoidHom.ext
  intro x
  let a := ClassicalLift.compactLift d.standard.line k
  change g.graded a x = χ.val k.val • F.good.graded a x
  induction x using BMSZ.AC.by_terms with
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
  | ht i y =>
    rw [N.move_class,M.move_class,← map_smul]
    exact congrArg (F.levels.term i) (Subtype.ext (h.compact_apply k y.val))

theorem Recorded.unchanged (h : Recorded d M xs w)
    (ht : ClassicalCover (cover S.space S.sig.kind n))
    (e : Signed d (UnitaryCharacter.trivial S.G) M N) : Recorded d N xs w := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨g,ha,hg⟩ := e.grading ht F
  have he : g.graded ∘ ClassicalLift.compactLift d.standard.line =
      F.good.graded ∘ ClassicalLift.compactLift d.standard.line := by
    rw [hg]
    exact funext fun k ↦ one_smul ℂ _
  refine ⟨⟨F.levels,g,ha⟩,?_⟩
  exact he.symm ▸ hF

open BMSZ.Howe.SmoothTower (rowCover orthogonal)
theorem Recorded.twist (h : Recorded d M xs w)
    (ht : ClassicalCover (cover S.space S.sig.kind n)) (e : Signed d χ M N)
    (ho : orthogonal S) (p q : ℕ)
    (hχ : ∀ k : S.native.K, χ.val k.val =
      Characters.character (rowCover S) p q (ClassicalLift.compactLift d.standard.line k))
    (hw : MultiplicityFree (linearTwist ((-1)^p) ((-1)^q) w)) :
    Recorded d N xs (linearTwist ((-1)^p) ((-1)^q) w) := by
  obtain ⟨F,hf,hv,hp⟩ := h
  obtain ⟨g,ha,hg⟩ := e.grading ht F
  have hr := FamilyBounds.kind S
  have hd : S.space.d = 1 ∧ S.space.ε = 1 := by
    rw [hr.1,hr.2]
    rcases ho with a|a <;> rw [a] <;> exact ⟨rfl,rfl⟩
  obtain ⟨hv',hp'⟩ := compact_pair (rowIndex S xs) (row_normal S) hr (row_correction S)
    (row_covers d) hd.1 hd.2 p q hv hp hf
  refine ⟨⟨F.levels,g,ha⟩,?_⟩
  change GradedMark (row_covers d) xs (g.graded ∘ ClassicalLift.compactLift d.standard.line) _
  rw [hg,funext hχ]
  exact ⟨hw,hv',hp'⟩

end BMSZ.AC.HC
