import CombUnipotent.CountingProof.HeckeComponent
import CombUnipotent.CountingProof.HOneQProduct
import CombUnipotent.CountingProof.HOneQDead
import CombUnipotent.CountingProof.HOneQReduce

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The product formula on a single component. -/
theorem component_product [Fintype I] (g h : G) (j k : Component ρ d o) :
    basedEntry ρ d (g * h) j.val k.val =
      ∑ i : Component ρ d o, basedEntry ρ d h j.val i.val * basedEntry ρ d g i.val k.val := by
  rw [basedEntry_mul ρ d]
  exact (component_sum ρ d o (fun i => basedEntry ρ d h j.val i * basedEntry ρ d g i k.val) (fun i hi => component_outside ρ d o g h j k i hi)).symm

end BMSZ.Counting.Hecke
