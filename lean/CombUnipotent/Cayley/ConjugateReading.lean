import CombUnipotent.Cayley.MarkedBijection
import CombUnipotent.Cayley.Orbits

/-! # Conjugation of the stabilizer readings on a graded nilpotent orbit -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind}
open BMSZ.ClassicalSpace.PolarOrbit BMSZ.Analysis.SectionTen.Moment.Cycle BMSZ.Orbit.MYD
variable {G : Type*} [Group G] {p : PolarOrbit.Cover G C}
  {E : ILS} {η : G →* ℂ} {χ : G → ℂ}
variable {x y : Module.End ℂ V} {g i : G} (hg : (p.rep g).conj x = y)

omit [FiniteDimensional ℂ V] in
theorem intertwine_back (p : Cover G C) (g i : G) (v : V) :
    p.rep g (p.rep (g⁻¹*i*g) v) = p.rep i (p.rep g v) := by
  rw [← mul_apply_eq_comp,← mul_apply_eq_comp,← map_mul,← map_mul,
    ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

omit [FiniteDimensional ℂ V] in
theorem char_back (η : G →* ℂ) (g i : G) : η (g⁻¹*i*g) = η i := by
  rw [map_mul,map_mul,mul_right_comm,← map_mul,inv_mul_cancel,map_one,one_mul]

include hg

omit [FiniteDimensional ℂ V] in
theorem central_back (hi : PolarOrbit.Central C y (p.rep i)) :
    PolarOrbit.Central C x (p.rep (g⁻¹*i*g)) where
  grade := (C.mem_complexK.mp (p.compact _)).2
  commute v := by
    apply (p.rep g).injective
    rw [← KS.conj_eq.mp hg,intertwine_back,hi.commute,KS.conj_eq.mp hg,intertwine_back]

theorem band_back (hi : PolarOrbit.Central C y (p.rep i)) (n : ℕ) (z : ℂ) :
    band C x (p.rep (g⁻¹*i*g)) n z = band C y (p.rep i) n z := by
  have ha := PolarOrbit.Graded.kernel_map (p.rep g) (KS.conj_eq.mp hg)
    (C.mem_complexK.mp (p.compact g)).2 n z
  apply detOn_congr ((central_back hg hi).stable_end n z) (hi.stable_end n z)
    ((p.rep g).ofSubmodules _ _ ha)
  intro v
  exact intertwine_back p g i v.val

theorem row_back (hi : PolarOrbit.Central C y (p.rep i)) (n : ℕ) (z : ℂ) :
    PolarOrbit.row C x (p.rep (g⁻¹*i*g)) n z = PolarOrbit.row C y (p.rep i) n z := by
  rw [PolarOrbit.row,PolarOrbit.row,band_back hg hi,band_back hg hi]

theorem fits_forward (hf : Fits C x E) : Fits C y E := by
  intro n a ha
  exact (hf n a ha).trans (PolarOrbit.Graded.same (p.rep g) (KS.conj_eq.mp hg)
    (C.mem_complexK.mp (p.compact g)).2 n a ha)

def pushReading {ψ : G → ℂ} (h : ∀ i, PolarOrbit.Central C y (p.rep i) →
    ψ i = χ (g⁻¹*i*g)) (r : Reading p x E η χ) : Reading p y E η ψ where
  support := r.support
  power := r.power
  zero := r.zero
  marked := r.marked
  formula i hi := by
    simp only [h i hi,r.formula _ (central_back hg hi),char_back,row_back hg hi]

theorem same_label (hr : PolarOrbit.Graded.Realizes C s) (hc : Correction p η)
    (hx : x ∈ C.p) (hn : IsNilpotent x) (hy : y ∈ C.p) (hm : IsNilpotent y)
    (e : Datum p x) (d : Datum p y)
    (h : ∀ i, PolarOrbit.Central C y (p.rep i) → d.action i = e.action (g⁻¹*i*g)) :
    Datum.label hr hy hm hc d = Datum.label hr hx hn hc e := by
  obtain ⟨F,⟨r⟩,hf,ht,he⟩ := Datum.spec hr hx hn hc e
  exact (Datum.independent hr hy hm hc d (pushReading hg h r) (fits_forward hg hf) ht).trans he

end Levi

end BMSZ.Cayley
