import CombUnipotent.MYD.ThetaCoeffPullback
import CombUnipotent.MYD.ThetaCoeffSupport

/-! # The ordinary lift matrix on an arbitrary pair of real forms -/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS
open scoped Classical
variable {γ : RootType} {E F : ILS} {xs : DualPart} {w z : Signs}
  {f : MarkedCycle →ₗ[ℤ] MarkedCycle}

/-- The two properties of the matrix on the actual source and target fibres.
A row reads one source coefficient or is identically zero. -/
structure Pullback (γ : RootType) (xs : DualPart) (w z : Signs)
    (f : MarkedCycle →ₗ[ℤ] MarkedCycle) : Prop where
  target : ∀ v ∈ Submodule.span ℤ
      (markedFibre (ordinary γ).dual (DualPart.momentDescent xs (w.1+w.2)) w),
    f v ∈ Submodule.span ℤ (markedFibre (ordinary γ) xs z)
  coeff : ∀ v ∈ Submodule.span ℤ
      (markedFibre (ordinary γ).dual (DualPart.momentDescent xs (w.1+w.2)) w),
    ∀ F, Typed (ordinary γ) F → HasShape F.unmark xs → sig F.unmark = z →
      f v F.marked = readCoeff v (inverse? γ w F)

theorem bd_matrix (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hp : Partition true xs) (hw : RowOK (ordinary γ).dual w) (hz : z.1 + z.2 = xs.sum) :
    Pullback γ xs w z (bdCorrected γ z.1 z.2 ((w.1+w.2-xs.tail.sum)/2)) := by
  let k := (w.1+w.2-xs.tail.sum)/2
  have hu : w.1 = w.2 := by rcases ho with rfl|rfl|rfl <;> exact hw
  have hh : DualPart.momentDescent xs (w.1+w.2) = DualPart.addFirst (2*k) xs.tail := by
    have ht := pair_sum_even (xs := xs.tail) hp.parity
    rw [DualPart.momentDescent,show 2*k = w.1+w.2-xs.tail.sum by dsimp [k]; omega]
  constructor
  · intro v hv
    rw [hh] at hv
    induction hv using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨E,he,hs,_,rfl⟩ := hm
      rcases bdCorrected_target ho he hp.sorted hs hz with h|h
      · rw [h]; exact Submodule.zero_mem _
      · exact Submodule.subset_span h
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a _ _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ _ hx
  · intro v hv F hf ht hs
    rw [hh] at hv
    subst z
    exact bd_pullback ho hp.sorted hf ht hv

theorem cm_matrix (hm : γ = .C ∨ γ = .M)
    (hp : Partition false xs) (hr : RowOK (ordinary γ) z) (hz : z.1 + z.2 = xs.sum) (w : Signs) :
    Pullback γ xs w z
      (cm γ (γ.cmExponent (intPair w)) (w.1+w.2-xs.tail.sum) (diagonal xs)) := by
  have hu : z.1 = z.2 := by rcases hm with rfl|rfl <;> exact hr
  constructor
  · intro v hv
    rw [show z = eqPair (xs.sum/2) by simp only [Prod.ext_iff,eqPair]; omega]
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨E,he,hs,_,rfl⟩ := h
      exact cm_target hm he hp hs _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a _ _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ _ hx
  · intro v hv F hf ht _
    exact cm_pullback hm hp.sorted hf ht hv

/-- The common criterion for the four ordinary targets, with arbitrary
defect and the actual moment descent of Lemma 4.4. -/
theorem ordinary_matrix (hp : Partition (orthogonal (ordinary γ)) xs)
    (hw : RowOK (ordinary γ).dual w) (hr : RowOK (ordinary γ) z) (hz : z.1+z.2 = xs.sum) :
    let δ := w.1 + w.2 - xs.tail.sum
    Pullback γ xs w z (if γ = .C ∨ γ = .M then
      cm γ (γ.cmExponent (intPair w)) δ (diagonal xs) else bdCorrected γ z.1 z.2 (δ/2)) := by
  intro δ
  split
  · next hm => exact cm_matrix hm (by rcases hm with rfl|rfl <;> exact hp) hr hz _
  · next hn =>
    have ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D := by cases γ <;> simp_all
    exact bd_matrix ho (by rcases ho with rfl|rfl|rfl <;> exact hp) hw hz

theorem Pullback.generator_coeff (h : Pullback γ xs w z f)
    (he : Typed (ordinary γ).dual E)
    (hs : HasShape E.unmark (DualPart.momentDescent xs (w.1+w.2))) (hw : sig E.unmark = w)
    (hf : Typed (ordinary γ) F) (ht : HasShape F.unmark xs) (hz : sig F.unmark = z) :
    f (generator E) F.marked =
      if Descends F.unmark E.unmark ∧ Compatible γ w E F then 1 else 0 := by
  rw [h.coeff _ (Submodule.subset_span ⟨E,he,hs,hw,rfl⟩) F hf ht hz,readCoeff_generator hw]

theorem Pullback.inverse_exists (h : Pullback γ xs w z f) (hp : xs.SortedGE)
    (hw : RowOK (ordinary γ).dual w) (hf : Typed (ordinary γ) F)
    (ht : HasShape F.unmark xs) (hz : sig F.unmark = z) :
    (inverse? γ w F).isSome ↔
      ∃! c, c ∈ markedFibre (ordinary γ).dual (DualPart.momentDescent xs (w.1+w.2)) w ∧
        f c F.marked = 1 := by
  constructor
  · intro hx
    obtain ⟨X,he⟩ := Option.isSome_iff_exists.mp hx
    have hu := inverse_source hp hf ht hw he
    refine ⟨generator X,⟨hu,?_⟩,?_⟩
    · rw [h.coeff _ (Submodule.subset_span hu) _ hf ht hz,he]
      exact Finsupp.single_eq_same
    · rintro c ⟨hc,hc'⟩
      rw [h.coeff _ (Submodule.subset_span hc) _ hf ht hz,he] at hc'
      obtain ⟨Y,_,_,_,rfl⟩ := hc
      change generator Y X.marked = 1 at hc'
      by_cases hh : X.marked = Y.marked
      · rw [generator,generator,hh]
      · exact (zero_ne_one ((Finsupp.single_eq_of_ne hh).symm.trans hc')).elim
  · rintro ⟨c,⟨hc,hc'⟩,_⟩
    rw [h.coeff _ (Submodule.subset_span hc) _ hf ht hz] at hc'
    cases hx : inverse? γ w F with
    | some => rfl
    | none =>
      rw [hx] at hc'
      exact (zero_ne_one hc').elim

end BMSZ.Orbit.MYD.Theta
