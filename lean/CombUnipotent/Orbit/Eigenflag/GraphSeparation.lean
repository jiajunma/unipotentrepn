import CombUnipotent.Orbit.Eigenflag.GraphKernels

/-! # Distinct minimal primes without separation in the special fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {A S : Type*} [CommRing A] [CommRing S] {ι : Type*}
  {f : A →+* (ι → S)} {s : A} {n : ℕ}

/-- Before inverting s, a common power still produces a
function supported on any prescribed component. -/
theorem graph_separator [IsDomain S] (h : power_bound f s n)
    (hs : ∀ i, f s i ≠ 0) (i : ι) :
    ∃ b : A, b ∉ graph_kernel f i ∧ ∀ j, j ≠ i → b ∈ graph_kernel f j := by
  classical
  obtain ⟨b,hb⟩ := h (Pi.single i 1)
  refine ⟨b,?_,fun j hj ↦ ?_⟩
  · rw [graph_kernel_mem,hb,Pi.mul_apply,Pi.pow_apply,Pi.single_eq_same,mul_one]
    exact pow_ne_zero _ (hs i)
  · rw [graph_kernel_mem,hb,Pi.mul_apply,Pi.single_eq_of_ne hj,mul_zero]

theorem graph_incomparable [IsDomain S] (h : power_bound f s n)
    (hs : ∀ i, f s i ≠ 0) {i j : ι} (hij : graph_kernel f i ≤ graph_kernel f j) : i = j := by
  by_contra he
  obtain ⟨b,hb,ht⟩ := graph_separator h hs j
  exact hb (hij (ht i he))

theorem graph_minimal [Finite ι] [IsDomain S] (hi : Function.Injective f)
    (h : power_bound f s n) (hs : ∀ i, f s i ≠ 0) (i : ι) :
    IsMinimalPrime (graph_kernel f i) := by
  refine ⟨⟨graph_prime f i,bot_le⟩,?_⟩
  intro p hp he
  obtain ⟨j,hj⟩ := prime_contains_graph hi p hp.1
  rwa [← graph_incomparable h hs (hj.trans he)]

theorem graph_minimal_primes [Finite ι] [IsDomain S] (hi : Function.Injective f)
    (h : power_bound f s n) (hs : ∀ i, f s i ≠ 0) :
    minimalPrimes A = Set.range (graph_kernel f) ∧ Function.Injective (graph_kernel f) := by
  refine ⟨Set.ext fun p ↦ ?_,fun i j he ↦ graph_incomparable h hs he.le⟩
  constructor
  · intro hp
    obtain ⟨i,he⟩ := prime_contains_graph hi p hp.1.1
    exact ⟨i,le_antisymm he (hp.2 ⟨graph_prime f i,bot_le⟩ he)⟩
  · rintro ⟨i,rfl⟩
    exact graph_minimal hi h hs i

end BMSZ.Orbit.Eigenflag
