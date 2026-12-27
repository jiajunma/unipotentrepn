import CombUnipotent.Cayley.MultiplicityQuotient
import CombUnipotent.Cayley.Radical
import CombUnipotent.Analysis.IntegralMarkRow

/-! # The primitive row action factors through the actual triple centralizer -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]
variable {s : Analysis.Kind} (hs : RowType C s 0) {n : ℕ} {z : ℂ}

omit [FiniteDimensional ℂ V] in
theorem polar (a : Central t) : PolarOrbit.Central C t.X a.val :=
  ⟨(C.mem_complexK.mp a.prop.1).2,a.prop.2⟩

theorem to_primitive (a : Central t) (n : ℕ) (z : ℂ) :
    (polar a).primitive n z = (polar (sectionMap t (projection t a))).primitive n z := by
  let b := sectionMap t (projection t a)
  have hh : a.val.toLinearMap - b.val.toLinearMap ∈ range (delta t.X t.X) := projects a
  have hc : delta t.X t.X (a.val.toLinearMap - b.val.toLinearMap) = 0 := by
    rw [map_sub,delta_central,delta_central,sub_zero]
  let U := C.kernelEnd t.X n z
  let Q := (C.kernelEnd t.X (n+1) z).comap U.subtype
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := Q.mkQ_surjective y
  change Q.mkQ (((polar a).stable_end n z).auto x) =
    Q.mkQ (((polar b).stable_end n z).auto x)
  apply (Submodule.Quotient.eq Q).mpr
  change a.val x.val - b.val x.val ∈ C.kernelEnd t.X (n+1) z
  have hv := raises_level hc hh (i := n) (x := x.val) ⟨x.prop.1.1,x.prop.2⟩
  have hg := U.sub_mem ((polar a).stable_end n z _ x.prop) ((polar b).stable_end n z _ x.prop)
  exact ⟨hg.1,hv.2⟩

theorem row_factors (a : Central t) (n : ℕ) (z : ℂ) :
    PolarOrbit.row C t.X a.val n z = PolarOrbit.row C t.X (projection t a).val n z := by
  rw [← (polar a).det_primitive,to_primitive,PolarOrbit.Central.det_primitive]
  rfl

end Levi

end BMSZ.Cayley
