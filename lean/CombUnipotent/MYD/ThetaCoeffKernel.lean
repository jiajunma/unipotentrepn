import CombUnipotent.MYD.ThetaCoeffMatrix

/-! # Kernels of the ordinary lifts on a fixed source fibre -/

noncomputable section
namespace BMSZ.Orbit.MYD.Theta
open SYD _root_.ILS
open scoped Classical
variable {γ : RootType} {E D : ILS} {xs : DualPart} {w z : Signs}
  {f : MarkedCycle →ₗ[ℤ] MarkedCycle} {v : MarkedCycle} {x : MarkedPoint}

abbrev sourceFibre (γ : RootType) (xs : DualPart) (w : Signs) : Set MarkedCycle :=
  markedFibre (ordinary γ).dual (DualPart.momentDescent xs (w.1+w.2)) w

private theorem support_target (h : Pullback γ xs w z f)
    (hv : v ∈ Submodule.span ℤ (sourceFibre γ xs w)) (hx : f v x ≠ 0) :
    ∃ F, Typed (ordinary γ) F ∧ HasShape F.unmark xs ∧ sig F.unmark = z ∧ F.marked = x := by
  obtain ⟨_,F,rfl⟩ := x
  obtain ⟨G,hg,ht,hz,he⟩ := markedFibre_of_coeff (h.target v hv) (E := F) hx
  exact ⟨G,hg,ht,hz,Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) he⟩

/-- A nonzero matrix entry reads the same source coordinate in every cycle. -/
theorem Pullback.read_at (h : Pullback γ xs w z f)
    (he : generator E ∈ sourceFibre γ xs w) (hx : f (generator E) x ≠ 0)
    (hv : v ∈ Submodule.span ℤ (sourceFibre γ xs w)) :
    f v x = v E.marked := by
  obtain ⟨F,hf,ht,hz,rfl⟩ := support_target h (Submodule.subset_span he) hx
  rw [h.coeff _ (Submodule.subset_span he) _ hf ht hz] at hx
  rw [h.coeff _ hv _ hf ht hz]
  cases hh : inverse? γ w F with
  | none => rw [hh] at hx; exact (hx rfl).elim
  | some G =>
    rw [hh] at hx
    have he' : G.marked = E.marked := by
      by_contra hn
      exact (hx (Finsupp.single_eq_of_ne hn)).elim
    exact congrArg v he'

theorem Pullback.disjoint (h : Pullback γ xs w z f)
    (he : generator E ∈ sourceFibre γ xs w) (hd : generator D ∈ sourceFibre γ xs w)
    (hne : E.marked ≠ D.marked) :
    Disjoint (f (generator E)).support (f (generator D)).support := by
  apply Finset.disjoint_left.mpr
  intro y hy hy'
  apply Finsupp.mem_support_iff.mp hy'
  rw [h.read_at he (Finsupp.mem_support_iff.mp hy) (Submodule.subset_span hd)]
  exact Finsupp.single_eq_of_ne hne

/-- A virtual cycle is killed exactly when every generator occurring
in it is killed. In particular, cancellation cannot enlarge the kernel. -/
theorem Pullback.zero_iff (h : Pullback γ xs w z f)
    (hv : v ∈ Submodule.span ℤ (sourceFibre γ xs w)) :
    f v = 0 ↔ ∀ E : ILS, v E.marked ≠ 0 → f (generator E) = 0 := by
  constructor
  · intro hz E he
    by_contra hn
    obtain ⟨y,hy⟩ := Finsupp.support_nonempty_iff.mpr hn
    exact he ((h.read_at (markedFibre_of_coeff hv he)
      (Finsupp.mem_support_iff.mp hy) hv).symm.trans (by rw [hz]; rfl))
  · intro hg
    by_contra hn
    obtain ⟨y,hy⟩ := Finsupp.support_nonempty_iff.mpr hn
    have hx := Finsupp.mem_support_iff.mp hy
    obtain ⟨F,hf,ht,hz,rfl⟩ := support_target h hv hx
    rw [h.coeff v hv _ hf ht hz] at hx
    cases he : inverse? γ w F with
    | none => rw [he] at hx; exact hx rfl
    | some G =>
      rw [he] at hx
      have hu := h.coeff _ (Submodule.subset_span (markedFibre_of_coeff hv (E := G) hx))
        _ hf ht hz
      rw [hg G hx,he] at hu
      exact zero_ne_one (hu.trans Finsupp.single_eq_same)

theorem Pullback.injOn_iff (h : Pullback γ xs w z f) :
    Set.InjOn f (Submodule.span ℤ (sourceFibre γ xs w) : Set MarkedCycle) ↔
    ∀ E : ILS, generator E ∈ sourceFibre γ xs w → f (generator E) ≠ 0 := by
  constructor
  · intro hi E he hn
    exact generator_ne_zero E (hi (Submodule.subset_span he)
      (Submodule.zero_mem _) (hn.trans (map_zero f).symm))
  · intro hg u hu v hv he
    have hd := Submodule.sub_mem (Submodule.span ℤ (sourceFibre γ xs w)) hu hv
    have hz := (h.zero_iff hd).mp (by rw [map_sub,he,sub_self])
    apply sub_eq_zero.mp
    ext x
    obtain ⟨_,E,rfl⟩ := x
    by_contra hn
    exact hg E (markedFibre_of_coeff hd hn) (hz E hn)

/-- For B and D the only further condition after truncation is that
the new first pair be nonnegative. -/
theorem bd_injOn_iff (ho : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hp : Partition true xs) (hw : RowOK (ordinary γ).dual w) (hz : z.1 + z.2 = xs.sum) :
    let k := (w.1+w.2-xs.tail.sum)/2
    Set.InjOn (bdCorrected γ z.1 z.2 k) (Submodule.span ℤ (sourceFibre γ xs w) : Set MarkedCycle) ↔
      ∀ E : ILS, generator E ∈ sourceFibre γ xs w →
        k ≤ (mark E).1.toNat ∧ k ≤ (mark E).2.toNat ∧
          base (E.truncate ((k : ℤ),k)).unmark ≤ z := by
  intro k
  rw [(bd_matrix ho hp hw hz).injOn_iff]
  exact forall_congr' fun E ↦ forall_congr' fun _ ↦ bd_ne_zero ho

end BMSZ.Orbit.MYD.Theta
