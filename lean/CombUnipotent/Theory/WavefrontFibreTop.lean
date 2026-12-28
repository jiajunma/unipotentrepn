import CombUnipotent.Theory.WavefrontFibreOpen

/-! # Every nonempty top fibre has the specified centralizer multiplicity -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

variable (hp : Isotropic C P) (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)
    (hN : RealElement hp.adapted.space N) (hl : Below N ys)
    (ht : RealElement C T) (hc : HasColumns T (induceComplex s (finrank ℂ P) ys))

include hs hk hd hb hN hl ht hc

theorem intersection (hne : (flags hp N T).Nonempty) :
    HasColumns N ys ∧
    ∃ (X : Module.End ℂ V) (hx : RealElement C X)
      (htop : HasColumns X (induceComplex s (finrank ℂ P) ys)),
    X ∈ hp.realInductionSet N ∧ OpenOrbit C X (hp.realInductionSet N) ∧
      RealClasses.ofMatrix hx htop = RealClasses.ofMatrix ht hc ∧
      Nat.card (flags hp N T) = orbitIndex C X P ∧
      orbitIndex C X P = SYD.multiplicity s (finrank ℂ P) (finrank ℂ (ker N)) := by
  obtain ⟨_,X,hx,g,hg,_⟩ := hne
  have hor : RealOrbit C X T := ⟨g,hg⟩
  have htop : HasColumns X (induceComplex s (finrank ℂ P) ys) :=
    fun i ↦ (hor.ranks i).trans (hc i)
  have hn := top_requires_top hp hN hl hd hx htop
  have ho := open_of_shape hp hs hk hb hN hn hx htop
  have hr := (hp.induction_nilpotent hN hn.kill hx).1
  refine ⟨hn,X,hr,htop,hx,ho,?_,degree hp hs hk hN hn hx hg htop,?_⟩
  · exact (RealClasses.ofMatrix_eq _ _ _ _).mpr ⟨g,⟨hg.form,hg.real⟩,hg.act⟩
  exact hp.induced_index hs hN hn.kill hk (by rwa [dim_radical_ker hN.skew hn]) hx ho

end BMSZ.Theory.WavefrontRow.Incidence
