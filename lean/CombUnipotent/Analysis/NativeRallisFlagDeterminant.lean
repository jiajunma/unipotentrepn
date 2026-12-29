import CombUnipotent.Analysis.NativeRallisPaper

/-! # Restriction of the inducing block under a change of isotropic plane -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup ClassicalGroup.Family Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate

variable {R : ClassicalGroup}

variable {D E : Frame R.space} {g a b : R.G}
  (h : D.X.map (rep R g).val.toLinearMap = E.X) (e : g * a = b * g)

include e in
theorem commute_vector (x : R.V) :
    (rep R g).val ((rep R a).val x) = (rep R b).val ((rep R g).val x) := by
  have he := congrArg (rep R) e
  rw [map_mul,map_mul] at he
  exact congrArg (fun t ↦ t.val x) he

include h e in
theorem keeps_change : Keeps D.X (rep R a) ↔ Keeps E.X (rep R b) := by
  constructor
  · intro ha x hx
    rw [← h] at hx ⊢
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨_,ha y hy,commute_vector e y⟩
  · intro hb x hx
    have hx' : (rep R g).val x ∈ E.X := h ▸ Submodule.mem_map_of_mem hx
    have hy := hb _ hx'
    rw [← h,← commute_vector e x] at hy
    obtain ⟨z,hz,he⟩ := hy
    exact (rep R g).val.injective he ▸ hz

include h e in
theorem determinant_change (ha : Keeps D.X (rep R a)) (hb : Keeps E.X (rep R b)) :
    (D.block ha).det = (E.block hb).det := by
  let f := (rep R g).val.ofSubmodules D.X E.X h
  have he : f.toLinearMap.comp ((D.block ha).comp f.symm.toLinearMap) = E.block hb := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := f.surjective x
    change f (D.block ha (f.symm (f y))) = E.block hb (f y)
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext (commute_vector e y.val)
  rw [← he,LinearMap.det_conj]

end BMSZ.Theory.SiegelSeed
