import CombUnipotent.Analysis.IntegralCycleReflectionPrimitive
import CombUnipotent.Analysis.IntegralTenSeries

/-! # Full paired realizations along the induction from the empty painted diagram -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic PolynomialImage
open scoped Classical

open Graded BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal BMSZ.Orbit.MYD
open OrbitFibre OrbitFibre.Polarized DualPart _root_.Quaternionic
open BMSZ.Analysis.Positive BMSZ.Cayley.KS
open scoped Fibres

/-- The row inputs of the marked induction, with concrete compact assignments
and normalized oscillators. No paired cycle is supplied at any stage. -/
inductive Along : {xs : DualPart} → Paint xs → {S : Stage} →
    S.toClassicalGroup.CoverData → Smooth S → Prop where
  | empty {p : Paint []} {A : Stage} {X : Smooth A} {d : A.toClassicalGroup.CoverData}
      (u : p.Realizes A) (o : Origin A) (l : Line X) (hl : l.Correct)
      (r : assignedAt d (orbit p)) : Along p d X
  | next {xs : DualPart} {x : ℕ} {p : Paint (x :: xs)} {S A : Stage} {X : Smooth A}
      {a : S.toClassicalGroup.CoverData} {d : A.toClassicalGroup.CoverData}
      (s : p.Realizes S) (u : p.tail.Realizes A)
      (T : InductionStep.Theta S X x) (D : T.RowData s u)
      (small : S.sig.dim ≤ 1 → assignedAt a (orbit p))
      (large : ∀ hd : 2 ≤ S.sig.dim, Two.Normalized T.Ω a.standard.line d.standard.line ∧
        (assignedOutput (p.program s u hd) a T.descent.dual ∨ RankFormula a (orbit p)))
      (previous : Along p.tail d X) : Along p a T.rep

theorem values {V H : Type} [Group H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {ys : DualPart} {O : OrbitRanks V ys} {s : PolarOrbit.Cover H C}
    {k : Kind} {η : H →* ℂ} (J : Indexed s O) (hr : Graded.Realizes C k) (hc : Correction s η)
    {m : _root_.ILS.MarkedCycle} {v : (full s O).K} (hp : (v,m) ∈ paired s O k η)
    (hn : m ≠ 0) (hm : MultiplicityFree m) :
    v = decode J hr hc m ∧ v ∈ admissibleCone s O ∧ v ≠ 0 ∧
    weak s O v = MYD.forget m ∧ ∀ i : O.points, (full s O).weak v i ≤ 1 := by
  have hw : weak s O v = MYD.forget m := paired_weak J hp
  refine ⟨(paired_decode J hr hc hp).symm,paired_admissible hp,?_,hw,?_⟩
  · intro hzero
    exact hn (paired_unique J hr hc hp (paired s O k η).zero_mem hzero)
  intro i
  rw [← weak_self,hw]
  exact hm.weak_le_one i

namespace Along

variable {S : Stage} {xs : DualPart} {p : Paint xs} {a : S.toClassicalGroup.CoverData}
  {Y : Smooth S} (h : Along p a Y)

include h

theorem verified : Series p Y ∧ pairedAt a (orbit p) Y := by
  induction h with
  | empty u o l hl r =>
    exact ⟨.empty u o l hl,start _ _ r (o.initial u (Stage.empty_size u.rows) l hl)⟩
  | @next xs x p S A X a d s u T D small large _ ih =>
    refine ⟨.next s u T D ih.1,?_⟩
    by_cases hn : S.sig.dim ≤ 1
    · obtain ⟨ha,hs,⟨o⟩⟩ := D.small hn
      have h₀ := (T.descent.small hn).2.2.2.2
      obtain ⟨l,_⟩ := ih.1.verified.2 (by omega)
      obtain ⟨l',hl⟩ := T.singleton hn ha hs l
      exact start _ _ (small hn) (o.initial s hn l' hl)
    have hd : 2 ≤ S.sig.dim := by omega
    obtain ⟨hz,r|r⟩ := large hd
    · exact painted_step s u hd a d T hz D ih.1.verified.1 r ih.2
    exact rank_painted d a T s u hd hz D ih.1.verified.1 r ih.2

theorem theorem_10_9 :
    Result Y ∧ S.cycles.has Y.π p.cycle ∧ p.cycle ≠ 0 ∧ pairedAt a (orbit p) Y := by
  obtain ⟨g,e⟩ := h.verified
  obtain ⟨r,c,n⟩ := g.theorem_10_9
  exact ⟨r,c,n,e⟩

theorem theorem_5_1 :
    Nontrivial Y.E ∧ Positive.Irreducible (fun g ↦ (Y.π g).toLinearMap) ∧
    (∃ B : Form Y.E, UnitaryForm (fun g ↦ Y.π g) B) ∧
    Genuine S.native.defining Y.π ∧ annihilator Y.d = S.ideal ∧
    S.cycles.has Y.π p.cycle ∧ p.cycle ≠ 0 ∧ pairedAt a (orbit p) Y := by
  obtain ⟨g,e⟩ := h.verified
  obtain ⟨n,i,u,z,c,r,v⟩ := g.theorem_5_1
  exact ⟨n,i,u,z,c,r,v,e⟩

theorem filtration :
    let J := (orbitRanks_placed S.space (orbit p)).index (fixed S)
    ∃ (F : Layers S.V Y.E)
      (f : Layers.Good (S.native.paths a.finite) S.native.K.subtype (⇑Y.π) F)
      (v : G S → F.Gr →+ F.Gr) (d : Polarized.Compatible (fixed S) v) (r : ℕ),
      v ∘ lift a.standard.line = f.compact ∧ d.Algebraic ∧
      power F.Gr (output S.space (orbit p)) r = ⊥ ∧
      ((associated J (fixed_covers a)).value f.compact,p.cycle) ∈
        paired (fixed S) (orbitRanks S.space (orbit p)) S.sig.kind (root S.space S.sig.kind) ∧
      ((J.reduced (fixed_normal S)).associated (fixed_covers a)).value f.compact = p.cycle ∧
      ∀ n < r, ∀ i : (orbitRanks S.space (orbit p)).points,
        FibreAdmissible (d.layer (preserve d (orbit p)) n)
          ((orbitRanks S.space (orbit p)).matrix i) := by
  intro J
  obtain ⟨g,F,f,hf,hy⟩ := h.verified
  have hs := g.verified.1.induction.1
  obtain ⟨hN,⟨r,hm⟩,v,he,d,ha⟩ := valid_iff.mp hf
  refine ⟨F,f,v,d,r,he,ha,hm,?_⟩
  rw [← hs.cycle,← he]
  rw [← he] at hy
  obtain ⟨hp,_,hl⟩ := below_pair J (stage_kind S) (fixed_correction S) (fixed_normal S)
    (fixed_covers a) ha hm hy le_rfl (fun i ↦ (paint_free hs).weak_le_one i)
  exact ⟨hy,paired_unique J (stage_kind S) (fixed_correction S) hp hy rfl,hl⟩

theorem cycle :
    let J := (orbitRanks_placed S.space (orbit p)).index (fixed S)
    ∃ (F : Layers S.V Y.E)
      (f : Layers.Good (S.native.paths a.finite) S.native.K.subtype (⇑Y.π) F),
      let v := (associated J (fixed_covers a)).value f.compact
      v = decode J (stage_kind S) (fixed_correction S) p.cycle ∧
      v ∈ admissibleCone (fixed S) (orbitRanks S.space (orbit p)) ∧
      v ≠ 0 ∧ weak (fixed S) (orbitRanks S.space (orbit p)) v = MYD.forget p.cycle ∧
      ∀ i : (orbitRanks S.space (orbit p)).points,
        (full (fixed S) (orbitRanks S.space (orbit p))).weak v i ≤ 1 := by
  intro J
  obtain ⟨F,f,v,d,r,_,_,_,hp,_⟩ := h.filtration
  have hs := h.verified.1.verified.1.induction.1
  exact ⟨F,f,values J (stage_kind S) (fixed_correction S) hp h.theorem_10_9.2.2.1
    (hs.cycle ▸ paint_free hs)⟩

end Along

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
