import CombUnipotent.Analysis.IntegralCompareCut

/-! # Lower representatives in a quotient filtration lift to lower representatives -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
variable (F : Layers V X) (p : X →ₗ[ℂ] Y) (b : Coordinate V → Module.End ℂ Y)
  (hb : ∀ a x, p (F.act a x) = b a (p x))

include hb in
theorem preserves_ker (a : Coordinate V) (x : X) (hx : x ∈ p.ker) : F.act a x ∈ p.ker := by
  rw [LinearMap.mem_ker,hb,LinearMap.mem_ker.mp hx,map_zero]

theorem lift_lower (w : (F.image p b hb).sections) (hw : w ∈ (F.image p b hb).lower) :
    ∃ z : F.sections, z ∈ F.lower ∧ (F.maps p b hb).sections z = w := by
  obtain ⟨N,hN⟩ := w.prop.2
  have hd (n : ℕ) : ∃ x ∈ F.space (n-1), p x = w.val n := by
    cases n with
    | zero => exact ⟨0,Submodule.zero_mem _,by rw [map_zero,degree_zero]⟩
    | succ n => exact hw n
  choose u hu hp using hd
  let z : F.sections := ⟨fun n ↦ if n < N then u n else 0,by
    refine ⟨fun n ↦ ?_,N,fun n hn ↦ ite_eq_right (not_lt.mpr hn)⟩
    dsimp only
    split
    · exact F.mono (Nat.sub_le n 1) (hu n)
    · exact Submodule.zero_mem _⟩
  refine ⟨z,fun n ↦ ?_,Subtype.ext (funext (fun n ↦ ?_))⟩
  · change (if n+1 < N then u (n+1) else 0) ∈ F.space n
    split
    · exact hu (n+1)
    · exact Submodule.zero_mem _
  · change p (if n < N then u n else 0) = w.val n
    split
    · exact hp n
    · rw [map_zero,hN n (by omega)]

end BMSZ.Analysis.SectionTen.Moment.Layers
