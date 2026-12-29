import CombUnipotent.Howe.HistorySmooth
import CombUnipotent.Howe.IterateProperties

/-!
# Both arrows of H5 on the same row

Choose the first map before choosing the integral realization. For the
second map allow every equivariant continuous surjection, in particular
the actual open quotient associated with the given realization. Record
both kernels and the composite on the original algebraic vectors.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical
open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open BMSZ.AC Analysis.SectionTen.Moment Fock OrbitFibre.Polarized

variable {xs : DualPart} {x : ℕ}

abbrev rowPart {S : ClassicalGroup} (X : Action S.G) := FinitePart S (operators X)

variable {S : ClassicalGroup} {d : S.CoverData} {X Y : Action S.G}

theorem restriction {T : HC (rowCover S) (rowPart X)}
    (ht : RealizesFinite d (operators X) T (rowPart X).subtype) (hl : T.FiniteLength)
    (hx : CasselmanWallach d (operators X)) (hy : CasselmanWallach d (operators Y))
    (f : X.V →L[ℂ] Y.V) (he : X.Intertwines Y f) (ho : Function.Surjective f) :
    ∃ R : HC (rowCover S) (rowPart Y), R.FiniteLength ∧
      RealizesFinite d (operators Y) R (rowPart Y).subtype ∧
      ∃ q : HC.Projection T R, (HC.sub q.respects.ker).FiniteLength ∧
        (∀ z, (q.p z).val = f z.val) ∧ (∀ z, z ∈ q.p.ker ↔ z.val ∈ f.ker) ∧
        ∀ g : rowPart X →ₗ[ℂ] rowPart Y, (∀ z, (g z).val = f z.val) → g = q.p := by
  obtain ⟨R,hr,hj,q,⟨hq,hq',h⟩,_⟩ :=
    finite_projection ht hx.toSmoothModerate hy f ho he (row_classical S) hl
  let b : HC.Projection T R := ⟨q,hq,hq'⟩
  refine ⟨R,hr,hj,b,(b.length hl).1,h,?_,?_⟩
  · intro z
    change q z = 0 ↔ f z.val = 0
    exact ⟨fun hz ↦ (h z).symm.trans (congrArg Subtype.val hz),
      fun hz ↦ Subtype.ext ((h z).trans hz)⟩
  intro g hg
  exact LinearMap.ext fun z ↦ Subtype.ext ((hg z).trans (h z).symm)

variable (P : Choices) {p : Paint xs} {A : AlgebraicRow (groupAt p.kind p.sign)}

theorem AlgebraicHistory.projections (h : AlgebraicHistory p A) :
    A.M.FiniteLength ∧
    ∃ (j : A.V →ₗ[ℂ] (row_rep P p).V)
      (T : HC (rowCover (groupAt p.kind p.sign)) (rowPart (row_rep P p))),
      T.FiniteLength ∧ RealizesFinite (cover p.kind p.sign) (operators (row_rep P p)) T
        (rowPart (row_rep P p)).subtype ∧
    ∃ a : HC.Projection A.M T, (HC.sub a.respects.ker).FiniteLength ∧
      (∀ x, (a.p x).val = j x) ∧ a.p.ker = j.ker ∧
    ∀ i, Iterates p i →
      (row_rep P p).Quotient (repAt p i) ∧
      ∀ f : (row_rep P p).V →L[ℂ] (repAt p i).V,
        (row_rep P p).Intertwines (repAt p i) f → Function.Surjective f →
      ∃ R : HC (rowCover (groupAt p.kind p.sign)) (rowPart (repAt p i)),
        R.FiniteLength ∧ RealizesFinite (cover p.kind p.sign) (operators (repAt p i)) R
          (rowPart (repAt p i)).subtype ∧
      ∃ b : HC.Projection T R, (HC.sub b.respects.ker).FiniteLength ∧
        (∀ z, (b.p z).val = f z.val) ∧ (∀ z, z ∈ b.p.ker ↔ z.val ∈ f.ker) ∧
        ∀ x, (b.p (a.p x)).val = f (j x) := by
  obtain ⟨hl,j,T,ht,a,ha⟩ := h.projects P
  obtain ⟨hk,hT⟩ := a.length hl
  refine ⟨hl,j,T,hT,ht,a,hk,ha,?_,?_⟩
  · ext x
    change a.p x = 0 ↔ j x = 0
    exact ⟨fun hx ↦ (ha x).symm.trans (congrArg Subtype.val hx),
      fun hx ↦ Subtype.ext ((ha x).trans hx)⟩
  intro i hi
  refine ⟨hi.quotient P,?_⟩
  intro f he ho
  obtain ⟨R,hr,hj,b,hk',hb,hb',_⟩ :=
    restriction (X := row_rep P p) (Y := repAt p i) ht hT (row_smooth P p) hi.smooth f he ho
  exact ⟨R,hr,hj,b,hk',hb,hb',fun x ↦ (hb (a.p x)).trans (congrArg f (ha x))⟩

end BMSZ.Howe.SmoothTower
