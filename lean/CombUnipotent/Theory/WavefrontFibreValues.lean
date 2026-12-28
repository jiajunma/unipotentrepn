import CombUnipotent.Theory.WavefrontFibreCard

/-! # Evaluating the actual cycle homomorphism and the integer-valued top expansion -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}

open Analysis.SectionTen.Moment

variable (hp : Isotropic C P) (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)
    (ht : RealElement C T) (hc : HasColumns T (induceComplex s (finrank ℂ P) ys))

include hs hk hd hb

theorem orbitMap_card (hN : RealElement hp.adapted.space N) (hl : Below N ys) :
    hp.orbitMap s ys (restrictSource hp ys hN) (RealClasses.ofMatrix ht hc) =
      (Nat.card (flags hp N T) : ℤ) := by
  obtain ⟨a,ha⟩ := (projected_unique hp hs hk hd hb hN hl).exists
  rw [← projected_eq hp hN hl hd ha hs hk hb]
  exact projected_card hp hs hk hd hb hN hl ht hc ha

theorem top_card (w : Expansion hp ys) :
    hp.orbitMap s ys (top hp w) (RealClasses.ofMatrix ht hc) =
      ∑ j, w.coeff j * (Nat.card (flags hp (w.N j) T) : ℤ) := by
  rw [top,map_sum,_root_.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul,_root_.smul_apply,smul_eq_mul,
    orbitMap_card hp hs hk hd hb ht hc (w.real j) (w.below j)]

end BMSZ.Theory.WavefrontRow.Incidence
