import CombUnipotent.MYD.PositiveLift
import CombUnipotent.MYD.TypedThetaTarget
import CombUnipotent.MYD.StarMarkAll

/-! # From a prescribed orbit and signature to the lifted cycle

A fibre is defined on generators. Its integral span is the group on the
corresponding row functions, with the ambient coefficientwise order.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
open scoped Classical

variable {s : Kind} {xs : DualPart} {p q : Signs} {v w : MarkedCycle} {n : ℕ}
  {γ : RootType} {X : ILS}

/-- The free abelian group for one prescribed shape and ordered signature. -/
def fibreSpan (s : Kind) (xs : DualPart) (z : Signs) : Submodule ℤ MarkedCycle :=
  Submodule.span ℤ (markedFibre s xs z)

theorem fibreSpan_mem (h : v ∈ markedFibre s xs p) : v ∈ fibreSpan s xs p :=
  Submodule.subset_span h

theorem fibreSpan_le (s : Kind) (xs : DualPart) (p : Signs) :
    fibreSpan s xs p ≤ markedSpan s := by
  rw [fibreSpan, Submodule.span_le]
  exact fun _ h ↦ markedFibre_span h

theorem fibreSpan_support (hv : v ∈ fibreSpan s xs p) :
    ∀ x ∈ v.support, Finsupp.single x (1 : ℤ) ∈ markedFibre s xs p := by
  unfold fibreSpan at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨E,ht,hs,hz,rfl⟩ := hv
    intro x hx
    have h : x = E.marked := by simpa [generator] using hx
    exact ⟨E,ht,hs,hz,by rw [h]; rfl⟩
  | zero => simp
  | add v w _ _ ih jk =>
    intro x hx
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h|h
    · exact ih x h
    · exact jk x h
  | smul a v _ ih =>
    exact fun x hx ↦ ih x (Finsupp.support_smul hx)

theorem mem_fibreSpan (h : ∀ x ∈ v.support, Finsupp.single x (1 : ℤ) ∈ markedFibre s xs p) :
    v ∈ fibreSpan s xs p := by
  rw [← expansion v]
  exact Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ (fibreSpan_mem (h x hx))

theorem subcycle_mem (hv : v ∈ fibreSpan s xs p) (hw : 0 ≤ w) (hle : w ≤ v) :
    w ∈ fibreSpan s xs p := by
  apply mem_fibreSpan
  intro x hx
  have h := lt_of_lt_of_le (support_positive hw hx) (Finsupp.le_def.mp hle x)
  exact fibreSpan_support hv x (Finsupp.mem_support_iff.mpr h.ne')

theorem sources_of_descent (h : Good s xs n) (hp : Partition (orthogonal s) xs)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs n) q) : Sources s xs n q v := by
  intro x hx
  obtain ⟨E,ht,hs,hz,he⟩ := fibreSpan_support hv x hx
  have hy := (hs.size (h.descent hp).sorted).trans h.descent_size
  have hx' : E.marked = x := by
    by_contra hn
    have hc := congrArg (fun f : MarkedCycle ↦ f x) he
    simp [generator,Finsupp.single_eq_of_ne (Ne.symm hn)] at hc
  refine ⟨E,hx',⟨hp,ht.signed,?_,?_⟩,hy,hz⟩
  · rw [hy]
    exact h
  · rw [hy]
    exact hs


end BMSZ.Orbit.MYD
