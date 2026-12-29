import CombUnipotent.AC.DegreeShift

/-! # A surjection whose shifted symbol vanishes -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

namespace ZeroPrincipal

variable (k : Type) [CommRing k]

def point : Levels k k where
  piece n := if 0 ≤ n then ⊤ else ⊥
  mono i j h := by
    by_cases hi : 0 ≤ i
    · simp [hi,hi.trans h]
    simp [hi]
  exhaust x := ⟨0,by simp⟩

def identity : Raising (point k) (point k) where
  op := LinearMap.id
  raises n x h := (point k).mono (show n ≤ n+1 by omega) h

abbrev differential := (identity k).delayed 0

theorem onto : Function.Surjective (differential k).base := fun y ↦ ⟨y,rfl⟩

theorem gr_vanish : (differential k).gr = 0 := by
  let w : Raising (point k) (point k) := ⟨0,fun _ _ _ ↦ Submodule.zero_mem _⟩
  have he := (identity k).delayed_eq w 0 (by
    intro n x hx
    change x - 0 ∈ _
    rwa [sub_zero])
  unfold differential
  rw [he]
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := ((point k).delay (0+1)).symbol_onto v
  rw [Arrow.gr_symbol]
  change ((point k).delay 0).symbol 0 = 0
  exact map_zero _

theorem gr_nonzero [Nontrivial k] :
    ∃ x : ((point k).delay 0).Gr, x ≠ 0 := by
  let F := (point k).delay 0
  let z : ℤ → k := fun n ↦ if n = 0 then 1 else 0
  have hz : z ∈ F.rees := by
    constructor
    · intro n
      by_cases h : n = 0
      · simp [F,Levels.delay,point,h]
      simp [z,h]
    refine (Set.finite_singleton (0 : ℤ)).subset ?_
    intro n hn
    by_contra he
    exact hn (by simp [z,show n ≠ 0 from he])
  refine ⟨F.symbol ⟨z,hz⟩,?_⟩
  intro h
  obtain ⟨y,hy⟩ := (F.symbol_eq_zero _).1 h
  have hv := congrArg (fun u : F.rees ↦ u.val 0) hy
  change y.val (0-1) = z 0 at hv
  have hy0 := y.prop.1 (0-1)
  have h0 : y.val (0-1) = 0 := by simpa [F,Levels.delay,point] using hy0
  exact zero_ne_one (h0.symm.trans (hv.trans (by simp [z])))

def prev : Arrow ((point k).delay 2) ((point k).delay 1) :=
  ⟨0,fun _ _ _ ↦ Submodule.zero_mem _⟩

theorem compatible : Compatible k (prev k) (differential k) :=
  ⟨map_smul _,map_smul _,map_smul _⟩

/-- The image cokernel is zero but the kernel of the comparison contains
the class of one in degree zero. -/
theorem not_injective [Nontrivial k] :
    ¬ Function.Injective (compatible k).comparison := by
  obtain ⟨x,hx⟩ := gr_nonzero k
  obtain ⟨z,rfl⟩ := ((point k).delay 0).symbol_onto x
  have hz : (differential k).projection.lift z = 0 := by
    apply Subtype.ext
    funext n
    change (differential k).base.range.mkQ (z.val n) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact onto k _
  intro hi
  have he := hi (show (compatible k).comparison ((compatible k).nextMap.range.mkQ
      (((point k).delay 0).symbol z)) = (compatible k).comparison 0 by
    rw [Compatible.comparison_symbol,hz,map_zero,map_zero])
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at he
  obtain ⟨a,ha⟩ := he
  have hh : (differential k).gr a = _ := ha
  rw [gr_vanish] at hh
  exact hx hh.symm

end ZeroPrincipal

end BMSZ.AC.Filtered
