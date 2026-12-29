import CombUnipotent.Analysis.NativeRallisRows

/-!
# The full range of the scalar comparison in 7.10

Fix the large cover first. All signatures in the lower tower and all
upper signatures are read on the same two exterior blocks. In case (b)
the scalar source for either intermediate group is symplectic.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange

open Theory Theory.GoodIntegral Theory.WavefrontRow.Incidence Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity OscillatorChoice.Rallis Family.SiegelFactors
open Family ActualExtension ActualMargins QuotientDual Heisenberg Sharp
open scoped Classical
attribute [local instance] Two.model_poly polynormable_quotient StarExact.full_t2
  StarExact.full_smul

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup} {k : ℕ}

/-- The invariant Haar form in 7.9(e) is positive definite without
using the uniqueness of an irreducible quotient. -/
theorem scalar_unitary {S : ClassicalGroup} {l m n κ : ℕ}
    (d : Diagram S A U R l m n) (p : Block.StandardDiagram d)
    (h : Appears S.sig A.sig U.sig k κ) :
    Positive.UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) :=
  Orbital.haar_unitary h (OscillatorChoice.phases p) (Classical.choice (d.rallis_plane h))
    (d.rallis_admissible p h)

theorem Rows.upper_signature (Z : Rows s xs q A U R) (t : Signature)
    (hk : t.kind = Positive.source s) (hd : t.dim = xs.sum) :
    ∃ i : Cases s xs, (Z.group i).linearPart.sig = t := by
  obtain ⟨a,x,y,h⟩ := t
  change a = Positive.source s at hk
  subst a
  have hv : Valid s x y := by cases s <;> exact h
  let i : Cases s xs := ⟨((x,y),false),(tests_iff (allowed Z.setup) x y false).mpr
    ⟨hv,hd,by simp⟩⟩
  refine ⟨i,?_⟩
  change linearSource (Z.group i).sig = _
  rw [Z.signature]
  rfl

theorem lower_signature (t : Signature) (hk : t.kind = .Cstar)
    (hd : t.dim + 2 = xs.sum) :
    ∃ j : Lower xs, (LowerFamily.group j).linearPart.sig = t := by
  obtain ⟨a,x,y,h⟩ := t
  change a = Kind.Cstar at hk
  subst a
  change x+y+2 = xs.sum at hd
  let j : Lower xs := ⟨(x,y),(lower_signatures (xs := xs) _).mpr ⟨by dsimp; omega,h⟩⟩
  refine ⟨j,?_⟩
  change linearSource (LowerFamily.group j).sig = _
  rw [LowerFamily.group,OscillatorChoice.SignatureData.signature]
  rfl

theorem Rows.scalar_witness (Z : Rows s xs q A U R) (t : Signature)
    (hk : t.kind = Positive.source s)
    (hd : t.dim = xs.sum ∨ s = .Cstar ∧ t.dim+2 = xs.sum) :
    ∃ (S : ClassicalGroup) (l m n : ℕ) (d : Diagram S A U R l m n),
      S.linearPart.sig = t ∧ d.j = Z.block.j ∧ d.ι = Z.block.ι ∧
      Nonempty (Block.StandardDiagram d) ∧
      Appears S.sig A.sig U.sig xs.sum (kappa s xs.sum (q.1+q.2)) := by
  rcases hd with he|⟨hc,he⟩
  · obtain ⟨i,hi⟩ := Z.upper_signature t hk he
    let F := Z.doubled i
    exact ⟨_,_,_,_,F.d,hi,F.source,F.target,⟨F.standard⟩,Z.appears i⟩
  obtain ⟨j,hj⟩ := lower_signature t (hk.trans (by rw [hc]; rfl)) he
  let F := Z.entry hc j
  exact ⟨_,_,_,_,F.row,hj,(Z.lower_blocks hc j).1,(Z.lower_blocks hc j).2.1,
    ⟨OscillatorChoice.standard F.phases⟩,Z.lower_appears hc j⟩

/-- JAMS 7.10 with no hypothesis of simplicity or admissibility on either lift. -/
theorem lemma_7_10_all (a : Allowed s k) (r : R.CoverData) (e : Large s k R.sig) :
    ∃ (xs : DualPart) (q : Signs) (A U : ClassicalGroup) (Z : Rows s xs q A U R),
      xs.sum = k ∧ ∀ t : Signature, t.kind = Positive.source s →
      (t.dim = k ∨ s = .Cstar ∧ t.dim+2 = k) →
      ∃ (S : ClassicalGroup) (l m n : ℕ) (d : Diagram S A U R l m n)
        (p : Block.StandardDiagram d) (h : Appears S.sig A.sig U.sig k (kappa s k (q.1+q.2))),
        S.linearPart.sig = t ∧ d.j = Z.block.j ∧ d.ι = Z.block.ι ∧
        Overconvergent R S.linearPart (unitRep S.linearPart) (LinearMap.mul ℂ ℂ) ∧
        Positive.UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) ∧
        (∀ {x y z} (I : d.ScalarIntegral p x y z), d.ScalarComparison p h I) ∧
        ∃ x y z, ∃ I : d.ScalarIntegral p x y z, 0 < z ∧
          Projects (d.linearOscillator p) I (unitRep S.linearPart) ∧ d.ScalarComparison p h I := by
  obtain ⟨ys,b,A,U,h,⟨Z⟩⟩ := rows_exist a r e
  subst k
  refine ⟨ys,b,A,U,Z,rfl,?_⟩
  intro t ht hd
  obtain ⟨S,l,m,n,d,hs,hj,hi,⟨p⟩,hu⟩ := Z.scalar_witness t ht hd
  obtain ⟨ho,hI⟩ := d.lemma_7_10 p hu
  exact ⟨S,l,m,n,d,p,hu,hs,hj,hi,ho,scalar_unitary d p hu,
    fun I ↦ d.scalar_comparison_all p hu I,hI⟩

/-- All the signatures of JAMS 7.9(e) on one choice of exterior blocks, with the
same scalar lift and integral comparisons as in 7.10. -/
theorem lemma_7_9_e_all (a : Allowed s k) (r : R.CoverData) (e : Large s k R.sig) :
    ∃ (xs : DualPart) (q : Signs) (A U : ClassicalGroup) (Z : Rows s xs q A U R),
      xs.sum = k ∧ ∀ t : Signature, t.kind = Positive.source s →
      (t.dim = k ∨ s = .Cstar ∧ t.dim+2 = k) →
      ∃ (S : ClassicalGroup) (l m n : ℕ) (d : Diagram S A U R l m n)
        (p : Block.StandardDiagram d) (h : Appears S.sig A.sig U.sig k (kappa s k (q.1+q.2))),
        S.linearPart.sig = t ∧ d.j = Z.block.j ∧ d.ι = Z.block.ι ∧
        (Germs.action (residual d.ambient)).Simple ∧
        Positive.UnitaryForm (fun g ↦ residual d.ambient g) (Average.haar d h) ∧
        Overconvergent R S.linearPart (unitRep S.linearPart) (LinearMap.mul ℂ ℂ) ∧
        (∀ {x y z} (I : d.ScalarIntegral p x y z), d.ScalarComparison p h I) ∧
        ∃ x y z, ∃ I : d.ScalarIntegral p x y z, 0 < z ∧
          Projects (d.linearOscillator p) I (unitRep S.linearPart) ∧ d.ScalarComparison p h I := by
  obtain ⟨xs,q,A,U,Z,hk,hZ⟩ := lemma_7_10_all a r e
  refine ⟨xs,q,A,U,Z,hk,fun t ht hd ↦ ?_⟩
  obtain ⟨S,l,m,n,d,p,h,hs,hj,hi,ho,hu,hw⟩ := hZ t ht hd
  exact ⟨S,l,m,n,d,p,h,hs,hj,hi,(d.lemma_7_9_e p h).1,hu,ho,hw⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
