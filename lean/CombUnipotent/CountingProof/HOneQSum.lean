import CombUnipotent.CountingProof.HeckeComponent

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- Expansion of an ambient matrix coefficient. -/
theorem basedEntry_apply [Fintype I] (g : G) (x : V) (k : I) : d.repr (ρ g x) k = ∑ i : I, d.repr x i * basedEntry ρ d g i k := by
  classical
  calc
    d.repr (ρ g x) k = d.repr (ρ g (∑ i : I, d.repr x i • d i)) k := by
      rw [d.sum_repr]
    _ = ∑ i : I, d.repr x i * basedEntry ρ d g i k := by
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul, basedEntry]

end BMSZ.Counting.Hecke
