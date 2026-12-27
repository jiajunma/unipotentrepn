import CombUnipotent.Analysis.CartanRegularBoost

/-!
# Existence of a regular positive Gram spectrum

The exp(2 uᵢ) eigenvalues already exhaust the available number of
expanding slots. The remaining directions need no chosen basis.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Regular
open RootDensity ClassicalSpace Module Conjugacy Real

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {R : Signature} {m : ℕ} {a : C.realGroup}

theorem realized (D : PositiveDiagonal a m) {t : Coord R.rank} (hp : ∀ i, 0 ≤ t i)
    (s : Weights.Spectrum R.copies R.zeroWeights t D.d)
    {x : V} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r)
    (he : a.val x = (exp r : ℂ) • x) : ∃ j, t j = r := by
  obtain ⟨i,hi⟩ : ∃ i, D.d i = exp r := by
    by_contra! hn
    apply hx
    apply D.b.repr.injective
    ext i
    change D.b.coord i x = _
    rw [D.coord_eigen he i (hn i),map_zero]
    rfl
  rw [s.value] at hi
  have h := exp_injective hi
  generalize s.enum i = w at h
  rcases w with ⟨j,k,(_|_)⟩|l
  · change -t j = r at h
    linarith [hp j]
  · exact ⟨j,h⟩
  · change 0 = r at h
    exact (hr.ne h).elim

theorem exhaust {t u : Coord R.rank} (ht : Antitone t)
    (hu : u ∈ ordered R \ walls R) (h : ∀ i, ∃ j, t j = 2 * u i) :
    t ∉ walls R := by
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j hij
    have he : u i = u j := by linarith [hf i,hf j,congrArg t hij]
    exact abs_injective hu.2 (congrArg abs he)
  have hs := Finite.surjective_of_injective hi
  refine ((regular_iff R t).mpr ⟨?_,?_⟩).2
  · intro i j hij
    refine lt_of_le_of_ne (ht hij.le) fun he ↦ ?_
    obtain ⟨k,rfl⟩ := hs i
    obtain ⟨l,rfl⟩ := hs j
    have hkl : u k = u l := by linarith [hf k,hf l]
    exact hij.ne (congrArg f (abs_injective hu.2 (congrArg abs hkl)))
  · intro i
    obtain ⟨k,rfl⟩ := hs i
    rw [hf]
    exact mul_pos (by norm_num) (((regular_iff R u).mp hu).2 k)

variable [FiniteDimensional ℂ V]

theorem seed_of_directions (hf : R.Fits C) (X : Directions C R.rank) : Nonempty (Seed C R) := by
  obtain ⟨u,hu⟩ := regular_nonempty R
  obtain ⟨b,d,hd,he⟩ := C.polar_spectrum (X.element u)
  let A := C.polarGram (X.element u)
  let D : PositiveDiagonal A (finrank ℂ V) := ⟨b,d,hd,he⟩
  have hinv : C.inverter * A * C.inverter⁻¹ = A⁻¹ :=
    C.inverter_conj _ (C.polarGram_symmetric _)
  obtain ⟨t,ht,hp,⟨s⟩⟩ := D.ordered hinv R hf
  refine ⟨A,D,hinv,t,exhaust ht hu ?_,s⟩
  intro i
  have hA : A = X.element u * X.element u := by
    simpa only [one_mul] using polarGram_of_compact (k := 1)
      (C.compactGroup.one_mem) (X.element_inv u)
  apply realized D hp s (X.ne i) (mul_pos (by norm_num) (((regular_iff R u).mp hu).2 i))
  rw [hA]
  change X.boost u (X.boost u (X.x i)) = _
  rw [X.boost_eigen,map_smul,X.boost_eigen,smul_smul,two_mul,exp_add,Complex.ofReal_mul]

theorem seed (hf : R.Fits C) (hc : RealCopies R C) : Nonempty (Seed C R) := by
  obtain ⟨X⟩ := directions hf hc
  exact seed_of_directions hf X

def commonAxis (hf : R.Fits C) (hc : RealCopies R C) : Seed C R :=
  (seed hf hc).some

theorem decomposition {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
    (hf : R.Fits C) (hc : RealCopies R C) : (commonAxis hf hc).Decomposes M :=
  (commonAxis hf hc).decomposes M hf

end BMSZ.Analysis.Polar.Regular
