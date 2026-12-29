import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range

/-! # Uniform stabilization in the exponent of the parameter -/

namespace BMSZ.AC.Saturation
open Module

theorem uniform_colons {A : Type} [CommRing A] [IsNoetherianRing A]
    (f : ℕ → ℕ → Ideal A) (hf : Monotone f) (hk : ∀ n, Monotone (f n)) :
  ∃ N : ℕ, ∀ n, N ≤ n → ∀ k, f N k = f n k :=
  by
    have hnoeth :=
      monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian A A)
    obtain ⟨d, hd⟩ := hnoeth
      (⟨fun i => f i i, fun i j hij => le_trans (hf hij i) (hk j hij)⟩ :
        ℕ →o Ideal A)
    choose t ht using
      (fun k => hnoeth
        (⟨fun i => f i k, fun i j hij => hf hij k⟩ : ℕ →o Ideal A))
    let N := max d ((Finset.range d).sup t)
    refine ⟨N, fun n hn k => ?_⟩
    by_cases hkd : k < d
    · have htk : t k ≤ (Finset.range d).sup t :=
        Finset.le_sup (f := t) (Finset.mem_range.mpr hkd)
      have htN : t k ≤ N :=
        htk.trans (le_max_right d ((Finset.range d).sup t))
      have h1 : f (t k) k = f N k := by
        first
        | exact ht k N htN
        | exact (ht k N htN).symm
      have h2 : f (t k) k = f n k := by
        first
        | exact ht k n (htN.trans hn)
        | exact (ht k n (htN.trans hn)).symm
      exact h1.symm.trans h2
    · have hkd' : d ≤ k := le_of_not_gt hkd
      have hdN : d ≤ N :=
        le_max_left d ((Finset.range d).sup t)
      have hdn : d ≤ n := hdN.trans hn
      have hM : d ≤ max n k := hdn.trans (le_max_left n k)
      have hdiag : f d d = f (max n k) (max n k) := by
        first
        | exact hd (max n k) hM
        | exact (hd (max n k) hM).symm
      refine le_antisymm (hf hn k) ?_
      calc
        f n k ≤ f (max n k) (max n k) :=
          (hf (le_max_left n k) k).trans
            (hk (max n k) (le_max_right n k))
        _ = f d d := hdiag.symm
        _ ≤ f N k := (hf hdN d).trans (hk N hkd')

end BMSZ.AC.Saturation
