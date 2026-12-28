import CombUnipotent.Theory.WavefrontSheetStable

/-! # Disjoint local sheets around the whole finite fibre -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

variable {hp : Isotropic C P} {ν : Measure (Vertical C P)}
    {M : Orbital hp.adapted.space ys} {D : Orbital C (induceComplex s (finrank ℂ P) ys)}

structure Branches (hp : Isotropic C P) (ν : Measure (Vertical C P))
    (M : Orbital hp.adapted.space ys) (D : Orbital C (induceComplex s (finrank ℂ P) ys))
    (hN : RealElement hp.adapted.space N) (hn : HasColumns N ys)
    (ht : RealElement C T) (hc : HasColumns T (induceComplex s (finrank ℂ P) ys)) where
  A : flags hp N T → Set (Submodule ℂ V)
  O : flags hp N T → Set (Chart V)
  disjoint : Pairwise fun i j ↦ Disjoint (A i) (A j)
  near : ∀ i, O i ∈ 𝓝 (chart T)
  data : ∀ i, Sheet hp ν M D hN hn (RealClasses.ofMatrix ht hc) (A i) (O i)

theorem branches (H : LocalCharts hp ν M D) (hN : RealElement hp.adapted.space N)
    (hn : HasColumns N ys) (ht : RealElement C T)
    (hc : HasColumns T (induceComplex s (finrank ℂ P) ys))
    (hf : (flags hp N T).Finite) : Nonempty (Branches hp ν M D hN hn ht hc) := by
  obtain ⟨U,hU,hD⟩ := separate hf
  choose A hA _ O hO hd using fun i : flags hp N T ↦
    H hN hn ht hc _ i.prop _ (hU i.val)
  refine ⟨A,O,?_,hO,hd⟩
  intro i j hij
  exact (hD i.prop j.prop (fun e ↦ hij (Subtype.ext e))).mono (hA i) (hA j)

variable {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
    {ht : RealElement C T} {hc : HasColumns T (induceComplex s (finrank ℂ P) ys)}

def Branches.region (B : Branches hp ν M D hN hn ht hc) : Set (Chart V) :=
  window (RealClasses.ofMatrix ht hc) ∩ ⋂ i, B.O i

theorem Branches.neighbourhood [Finite (flags hp N T)] (B : Branches hp ν M D hN hn ht hc) :
    B.region ∈ 𝓝 (chart T) :=
  Filter.inter_mem (isolate ht hc) (Filter.iInter_mem.mpr B.near)

end BMSZ.Theory.WavefrontRow.Incidence
