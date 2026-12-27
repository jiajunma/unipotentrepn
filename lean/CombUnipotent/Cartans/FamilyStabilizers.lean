import CombUnipotent.Cartans.FamilyGeometry

/-! # Deriving the orbit list and stabilizer comparison from the geometric action -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open Orbit Symbols Continuation
open scoped Classical

variable {A B G : Type} [Group A] [Group B] [Group G]

theorem Line.Chart.lift_bijective {L : Line A} {M : Line B}
    (C : L.Chart M) (h : Function.Bijective C.map) : Function.Bijective C.lift := by
  constructor
  · intro a b he
    apply L.inj
    apply h.1
    apply mul_right_cancel (b := C.base)
    rw [← C.square,← C.square,he]
  · intro b
    obtain ⟨u,hu⟩ := h.2 (C.base * M.incl b * C.base⁻¹)
    have he : C.base * M.incl b = C.map u * C.base := by rw [hu,inv_mul_cancel_right]
    obtain ⟨a,rfl⟩ := C.full _ _ he
    exact ⟨a,M.inj (mul_left_cancel ((C.square a).trans he.symm))⟩

namespace OrbitTable.Geometry
variable {T U : OrbitTable G} (E : T.Geometry U)

/-- The induced bijection on full cross orbits. -/
def orbits : T.C ≃ U.C :=
  E.signed.owners (fun _ ↦ Function.surjective_id) (fun _ ↦ Function.surjective_id)

def chart (c : T.C) : (T.row c).line.Chart (U.row (E.orbits c)).line :=
  (T.row c).line.ofPoint E.cross.toMonoidHom (E.signed.base c)
    (E.signed.fixed_base c) (fun g ↦ E.signed.value g (T.start c))

def offset (c : T.C) : U.ambient := (E.chart c).base

theorem stabilizer (c : T.C) (w : T.ambient) :
    w ∈ T.stab c ↔
      (E.offset c)⁻¹ * E.cross w * E.offset c ∈ U.stab (E.orbits c) := by
  let C := E.chart c
  let u := E.offset c
  constructor
  · intro hw
    let a : T.stab c := ⟨w,hw⟩
    have he : u * (C.lift a).val = E.cross w * u := C.square a
    have hv : u⁻¹ * E.cross w * u = (C.lift a).val := by
      rw [mul_assoc,← he,inv_mul_cancel_left]
    change u⁻¹ * E.cross w * u ∈ _
    rw [hv]
    exact (C.lift a).property
  · intro hw
    let b : U.stab (E.orbits c) := ⟨_,hw⟩
    have he : C.base * (U.row _).line.incl b = C.map w * C.base := by
      change u * (u⁻¹ * E.cross w * u) = E.cross w * u
      rw [mul_assoc u⁻¹,mul_inv_cancel_left]
    obtain ⟨a,ha⟩ := C.full w b he
    exact ha ▸ (show (T.row c).line.incl a ∈ T.stab c from a.property)

/-- The comparison is obtained at the image of each base point. -/
def row (c : T.C) : RowChange id (T.row c) (U.row (E.orbits c)) where
  ambient := E.cross
  integral := E.integral
  base := (E.chart c).base
  small := Equiv.ofBijective _ ((E.chart c).lift_bijective E.cross.bijective)
  square := (E.chart c).square
  sign := (E.chart c).signs

include E in
theorem parameters {xs : DualPart} {s : Analysis.Kind} {z : Signs}
    {D : G ≃* integralPair xs s} {h : DualOrbit xs (root s)} {i : Branch}
    (hp : U.Parameters D h i z) : T.Parameters D h i z := by
  unfold Parameters at hp ⊢
  by_cases hf : Fits xs s z
  · rw [ite_eq_left hf] at hp ⊢
    obtain ⟨π,hπ⟩ := hp
    refine ⟨π ∘ E.orbits,fun k ↦ ?_⟩
    let e : {c // (π ∘ E.orbits) c = k} ≃ {d // π d = k} :=
      Equiv.subtypeEquiv E.orbits (fun _ ↦ Iff.rfl)
    exact (hπ k).relabel e (fun c ↦ E.row c.val)
  · rw [ite_eq_right hf] at hp ⊢
    exact ⟨fun c ↦ hp.false (E.orbits c)⟩

end OrbitTable.Geometry

end BMSZ.Counting.Cartans
