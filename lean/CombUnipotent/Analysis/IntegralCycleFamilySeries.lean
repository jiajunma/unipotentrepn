import CombUnipotent.Analysis.IntegralCycleFamilyRows

/-! # Induction from the empty painting with derived geometric upper bounds -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot BMSZ.Analysis.Positive

section

variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A}
  {p : Paint (x :: xs)} (s : p.Realizes S) (u : p.tail.Realizes A)
  (a : S.toClassicalGroup.CoverData) (d : A.toClassicalGroup.CoverData)
  (T : InductionStep.Theta S X x) (h : T.Characters p) (hd : 2 ≤ S.sig.dim)

/-- The only large-row hypotheses beyond the usual character and
infinitesimal theories are the matching family and principal series. -/
structure Row (T : InductionStep.Theta S X x) (s : p.Realizes S) (u : p.tail.Realizes A) : Prop where
  characters : T.Characters p
  small : S.sig.dim ≤ 1 → A.linear ∧ S.linear ∧ Nonempty (Origin S)
  large : ∀ hd : 2 ≤ S.sig.dim, CharacterLaw A ∧ CharacterLaw S ∧ Nonempty T.Theory ∧
    PrincipalRows T (p.program s u hd)

variable (r : Row T s u) (v : Ready p.tail d X)

include r v in
theorem Row.complete : T.RowData s u := by
  refine ⟨r.characters,r.small,fun h ↦ ?_⟩
  obtain ⟨hA,hS,D,F⟩ := r.large h
  exact ⟨hA,hS,D,T.comparison _ (forms s u d T h v F)⟩

include r v in
theorem advance (small : S.sig.dim ≤ 1 → assignedAt a (orbit p)) : Ready p a T.rep := by
  refine ⟨.next s u T (Row.complete s u d T r v) v.1,?_⟩
  by_cases hn : S.sig.dim ≤ 1
  · obtain ⟨ha,hs,⟨o⟩⟩ := r.small hn
    have h₀ := (T.descent.small hn).2.2.2.2
    obtain ⟨l,_⟩ := v.1.verified.2 (by omega)
    obtain ⟨l',hl⟩ := T.singleton hn ha hs l
    exact start _ _ (small hn) (o.initial s hn l' hl)
  have hd : 2 ≤ S.sig.dim := by omega
  obtain ⟨hA,hS,_,hF⟩ := r.large hd
  exact paired_output s u a d T r.characters hd v hF hA hS

/-- No lift comparison is a constructor argument. -/
inductive Verified : {xs : DualPart} → Paint xs → {S : Stage} →
    S.toClassicalGroup.CoverData → Smooth S → Prop where
  | empty {p : Paint []} {A : Stage} {X : Smooth A} {d : A.toClassicalGroup.CoverData}
      (u : p.Realizes A) (o : Origin A) (l : Line X) (hl : l.Correct)
      (e : assignedAt d (orbit p)) : Verified p d X
  | next {xs : DualPart} {x : ℕ} {p : Paint (x :: xs)} {S A : Stage} {X : Smooth A}
      {a : S.toClassicalGroup.CoverData} {d : A.toClassicalGroup.CoverData}
      (s : p.Realizes S) (u : p.tail.Realizes A)
      (T : InductionStep.Theta S X x) (r : Row T s u)
      (small : S.sig.dim ≤ 1 → assignedAt a (orbit p))
      (previous : Verified p.tail d X) : Verified p a T.rep

end

namespace Verified

variable {S : Stage} {xs : DualPart} {p : Paint xs} {a : S.toClassicalGroup.CoverData}
  {Y : Smooth S} (h : Verified p a Y)

include h

theorem ready : Ready p a Y := by
  induction h with
  | empty u o l hl e =>
    exact ⟨.empty u o l hl,start _ _ e (o.initial u (Stage.empty_size u.rows) l hl)⟩
  | next s u T r e _ ih => exact advance s u _ _ T r ih e

theorem theorem_10_9 :
    Result Y ∧ S.cycles.has Y.π p.cycle ∧ p.cycle ≠ 0 ∧ pairedAt a (orbit p) Y := by
  obtain ⟨hY,e⟩ := h.ready
  obtain ⟨r,c,n⟩ := hY.theorem_10_9
  exact ⟨r,c,n,e⟩

theorem cycle :
    let J := (orbitRanks_placed S.space (orbit p)).index (SquareRoot.fixed S)
    ∃ (F : Layers S.V Y.E)
      (f : Layers.Good (S.native.paths a.finite) S.native.K.subtype (⇑Y.π) F),
      let v := (associated J (fixed_covers a)).value f.compact
      v = decode J (stage_kind S) (fixed_correction S) p.cycle ∧
      v ∈ admissibleCone (SquareRoot.fixed S) (orbitRanks S.space (orbit p)) ∧ v ≠ 0 ∧
      weak (SquareRoot.fixed S) (orbitRanks S.space (orbit p)) v = MYD.forget p.cycle ∧
      ∀ i : (orbitRanks S.space (orbit p)).points,
        (full (SquareRoot.fixed S) (orbitRanks S.space (orbit p))).weak v i ≤ 1 := by
  intro J
  obtain ⟨g,F,f,_,hp⟩ := h.ready
  have hs := g.verified.1.induction.1
  rw [hs.cycle] at hp
  exact ⟨F,f,values J (stage_kind S) (fixed_correction S) hp h.theorem_10_9.2.2.1
    (hs.cycle ▸ paint_free hs)⟩

theorem theorem_5_1 :
    Nontrivial Y.E ∧ Positive.Irreducible (fun g ↦ (Y.π g).toLinearMap) ∧
    (∃ B : Form Y.E, UnitaryForm (fun g ↦ Y.π g) B) ∧
    Genuine S.native.defining Y.π ∧ annihilator Y.d = S.ideal ∧
    S.cycles.has Y.π p.cycle ∧ p.cycle ≠ 0 ∧ pairedAt a (orbit p) Y := by
  obtain ⟨g,e⟩ := h.ready
  obtain ⟨n,i,u,z,c,r,v⟩ := g.theorem_5_1
  exact ⟨n,i,u,z,c,r,v,e⟩

end Verified

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
