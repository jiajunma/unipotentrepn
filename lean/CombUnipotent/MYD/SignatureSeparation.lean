import CombUnipotent.MYD.MultiplicityOperators

/-! # Signature separation for arbitrary integral input cycles

The statements hold for every signed cut parameter. Different absolute
cuts from one signature cannot cancel each other when their outputs are
combined. This also treats the endpoints of the sum in (9.32).
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
open scoped Classical

variable {v w : MarkedCycle} {x y : MarkedPoint} {s : Kind} {p : Signs}
  {a b : ℤ × ℤ} {xs : DualPart}

theorem map_support_source (f : MarkedCycle →ₗ[ℤ] MarkedCycle) (hy : y ∈ (f v).support) :
    ∃ x ∈ v.support, y ∈ (f (Finsupp.single x 1)).support := by
  rw [← expansion v, map_sum] at hy
  obtain ⟨x,hx,hu⟩ := support_of_sum _ _ hy
  refine ⟨x,hx,Finsupp.mem_support_iff.mpr ?_⟩
  rw [Finsupp.mem_support_iff,map_zsmul,smul_apply] at hu
  exact fun hz ↦ hu (by rw [hz,smul_zero])

/-- Signature before naive descent. -/
def pointSig (x : MarkedPoint) : Signs := sig (Classical.choose (forgetPoint x).property)

theorem pointSig_marked (X : ILS) : pointSig X.marked = sig X.unmark := by
  have he : point (Classical.choose (forgetPoint X.marked).property) = point X.unmark :=
    (Subtype.ext (Classical.choose_spec (forgetPoint X.marked).property)).trans (forgetPoint_eq X)
  exact (fc_sig_congr he).2

theorem pointSig_of_fibre (hv : v ∈ fibreSpan s xs p) (hx : x ∈ v.support) :
    pointSig x = p := by
  obtain ⟨X,_,_,hq,he⟩ := fibreSpan_support hv x hx
  have hm : X.marked = x := by
    have ha : X.marked ∈ (generator X).support := by simp [generator]
    rw [he] at ha
    simpa using ha
  rw [← hm,pointSig_marked,hq]

theorem pointSig_cut (hv : v ∈ fibreSpan s xs p) (hy : y ∈ (linearTruncate a v).support) :
    pointSig y + absPair a = p := by
  obtain ⟨⟨_,X,rfl⟩,hx,hy⟩ := map_support_source _ hy
  have hs := pointSig_of_fibre hv hx
  change pointSig X.marked = p at hs
  rw [pointSig_marked] at hs
  change y ∈ (linearTruncate a (generator X)).support at hy
  rw [truncate_generator] at hy
  split at hy
  · next hc =>
    obtain rfl : y = (X.truncate a).marked := by simpa [generator] using hy
    rw [pointSig_marked,(fc_sig_congr (cut_abs hc).2).2,remove_sig (cut_abs hc).1,hs]
  · simp at hy

theorem cuts_apart (hv : v ∈ fibreSpan s xs p) (ha : absPair a ≠ absPair b) :
    Apart (linearTruncate a v) (linearTruncate b v) := by
  intro x hx y hy he
  have h : pointSig x = pointSig y := by
    exact congrArg (fun z : SYD.Point ↦ sig (Classical.choose z.property)) he
  have h₁ := pointSig_cut hv hx
  rw [h] at h₁
  exact ha (add_left_cancel (h₁.trans (pointSig_cut hv hy).symm))

theorem MultiplicityFree.split (hm : MultiplicityFree v) (hv : v ∈ fibreSpan s xs p) (δ : ℕ) :
    MultiplicityFree (Theta.split δ v) := by
  rw [Theta.split,LinearMap.sum_apply]
  refine MultiplicityFree.sum _ _ (fun _ _ ↦ hm.truncate _) ?_
  intro i _ j _ hn
  apply cuts_apart hv
  intro he
  exact hn (by simpa [absPair] using congrArg Prod.fst he)

/-- The signed multiplicity condition in (11.32), for any defect. -/
theorem MultiplicityFree.cm (hm : MultiplicityFree v) (hv : v ∈ fibreSpan s xs p)
    (γ : RootType) (j : ℤ) (δ : ℕ) (d : ℤ) :
    MultiplicityFree (Theta.cm γ j δ d v) :=
  ((hm.split hv δ).typed_augment _ _).character _

/-- The linear maps in (11.30), allowing any choice of the cut. -/
def cmCut (a : ℤ × ℤ) (j : ℤ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  (linearT j).comp ((linearAugment (0,0)).comp (linearTruncate a))

theorem cmCut_descent (hv : v ∈ fibreSpan s xs p) {j : ℤ} (hy : y ∈ (cmCut a j v).support) :
    descentSignAt y = intPair p - intPair (absPair a) := by
  rw [cmCut, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply (linearT j) (linearAugment (0,0))] at hy
  obtain ⟨⟨_,E,rfl⟩,hx,hy⟩ := map_support_source _ hy
  have he := pointSig_cut hv hx
  change pointSig E.marked + absPair a = p at he
  rw [pointSig_marked] at he
  change y ∈ (linearT j (linearAugment (0,0) (generator E))).support at hy
  rw [Augment.linearAugment_generator,T_generator] at hy
  obtain rfl : y = (ILS.charTwistCM ((0,0) :: E) j).marked := by simpa [generator] using hy
  rw [descentSignAt_marked,unmark_T,unmark_cons,List.tail_cons,← he]
  ext <;> simp [intPair]

theorem cmCut_signed (hv : v ∈ fibreSpan s xs p) (a : ℤ × ℤ) (j : ℤ) :
    descentSigns (cmCut a j v) ⊆ {intPair p - intPair (absPair a)} := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_descentSigns.mp hz
  exact Finset.mem_singleton.mpr (cmCut_descent hv hx)

end BMSZ.Orbit.MYD
