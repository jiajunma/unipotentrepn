import CombUnipotent.Howe.CenterBridge
import CombUnipotent.Howe.Combined

/-!
# The oscillator identity on the full lifts of the integral catalog

Both hypotheses are on the two differential operators of the same
row, already restricted to the histories of the catalog. The
triangular coefficients are required in the coordinates of the
supplied Harish-Chandra realizations. There is no choice of new
groups, oscillator, cover, or source representation.
-/

noncomputable section
namespace BMSZ.Howe.CenterTransfer
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.RootDensity Theory Theory.GoodOscillator
open scoped Classical


open Theory.GoodIntegral.Actual

theorem registered_transfer (L : LocalData)
    (test : ∀ {S A : Stage} {x : ℕ} {X : Smooth A} {a : Theta S X x} (r : RowFrame a),
      r ∈ L.fullLifts a →
      ∃ (v : Realization S.toClassicalGroup S.dirs) (v' : Realization A.toClassicalGroup A.dirs)
        (H : v.HarishChandra S.center) (H' : v'.HarishChandra A.center), Tests H H' r.w r.w')
    (lift : ∀ {S A : Stage} {x : ℕ} {X : Smooth A} {a : Theta S X x} (r : RowFrame a),
      r ∈ L.fullLifts a → Lifts S.center A.center r.w r.w') : Transfers L := by
  intro S A x X a r h
  obtain ⟨_,_,H,H',t⟩ := test r h
  exact Tests.row (r := r) t (lift r h)

variable {S A : Stage} {x : ℕ} {X : Smooth A} {a : Theta S X x}
  {v : Realization S.toClassicalGroup S.dirs}
  {v' : Realization A.toClassicalGroup A.dirs}
  {H : v.HarishChandra S.center} {H' : v'.HarishChandra A.center}

theorem Tests.central (r : RowFrame a) (test : Tests H H' r.w r.w')
    (lift : Lifts S.center A.center r.w r.w')
    (h : Infinitesimal X.d A.center.incl (A.center.character A.rows)) :
    Infinitesimal a.d S.center.incl (S.center.character S.rows) :=
  a.central ⟨r.w,r.w',r.left,r.right,r.op,r.transpose,test.transfer a.descent.delete.rank lift⟩ h

theorem registered_character (L : LocalData)
    (test : ∀ {S A : Stage} {x : ℕ} {X : Smooth A} {a : Theta S X x} (r : RowFrame a),
      r ∈ L.fullLifts a →
      ∃ (v : Realization S.toClassicalGroup S.dirs) (v' : Realization A.toClassicalGroup A.dirs)
        (H : v.HarishChandra S.center) (H' : v'.HarishChandra A.center), Tests H H' r.w r.w')
    (lift : ∀ {S A : Stage} {x : ℕ} {X : Smooth A} {a : Theta S X x} (r : RowFrame a),
      r ∈ L.fullLifts a → Lifts S.center A.center r.w r.w')
    (r : RowFrame a) (hr : r ∈ L.fullLifts a)
    (h : Infinitesimal X.d A.center.incl (A.center.character A.rows)) :
    Infinitesimal a.d S.center.incl (S.center.character S.rows) := by
  obtain ⟨_,_,_,_,t⟩ := test r hr
  exact t.central r (lift r hr) h

end BMSZ.Howe.CenterTransfer
