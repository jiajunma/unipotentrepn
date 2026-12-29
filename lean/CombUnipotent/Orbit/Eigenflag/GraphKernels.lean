import CombUnipotent.Orbit.Eigenflag.CompletedImage
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! # Primes over a finite union of graphs -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {A S : Type*} [CommRing A] [CommRing S] {ι : Type*}
  {f : A →+* (ι → S)} {s : A} {n : ℕ}

/-- Kernel of a projection from a subring of the product. -/
def graph_kernel (f : A →+* (ι → S)) (i : ι) : Ideal A :=
  RingHom.ker ((Pi.evalRingHom _ i).comp f)

theorem graph_kernel_mem {x : A} {i : ι} : x ∈ graph_kernel f i ↔ f x i = 0 := Iff.rfl

theorem graph_prime [IsDomain S] (f : A →+* (ι → S)) (i : ι) :
    (graph_kernel f i).IsPrime := RingHom.ker_isPrime _

theorem graph_intersection (hi : Function.Injective f) :
    (⨅ i, graph_kernel f i) = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  apply Ideal.mem_bot.mpr
  apply hi
  rw [map_zero]
  exact funext (Ideal.mem_iInf.mp hx)

theorem prime_contains_graph [Finite ι] (hi : Function.Injective f)
    (p : Ideal A) (hp : p.IsPrime) : ∃ i, graph_kernel f i ≤ p := by
  classical
  let _ := Fintype.ofFinite ι
  by_contra! h
  have he (i : ι) : ∃ a, a ∈ graph_kernel f i ∧ a ∉ p := Set.not_subset.mp (h i)
  choose a ha hb using he
  have hz : ∏ i, a i = 0 := by
    apply Ideal.mem_bot.mp
    rw [← graph_intersection hi]
    apply Ideal.mem_iInf.mpr
    intro i
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    rw [hb]
    exact Ideal.mul_mem_right b _ (ha i)
  have hm : ∏ i, a i ∈ p := by rw [hz]; exact p.zero_mem
  obtain ⟨i,_,hi'⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  exact hb i hi'

end BMSZ.Orbit.Eigenflag
