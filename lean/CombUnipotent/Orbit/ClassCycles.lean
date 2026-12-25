import CombUnipotent.Orbit.RealClasses

/-! # Integral cycles on the matrix classes of a given partition -/

noncomputable section

namespace BMSZ.Orbit
open Module Analysis SYD ClassicalSpace Finsupp

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {s : Kind} {xs : DualPart}

omit [FiniteDimensional ℂ V] in
theorem RealElement.length_readFrom (h : RealElement C T) (n l : ℕ) :
    (h.readFrom n l).length = l := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih => rw [readFrom,List.length_cons,ih]

theorem SYD.length_cols (E : SYD) : (cols E).length = E.length := by
  induction E with
  | nil => rfl
  | cons a E ih => rw [cols,List.length_cons,List.length_cons,ih]

theorem RealElement.read_shape (h : RealElement C T) (hc : HasColumns T xs) :
    cols (h.read xs.length) = xs := by
  apply List.ext_getElem (by rw [length_cols,RealElement.read,h.length_readFrom])
  intro i hi hj
  have he := (h.read_columns hc.kill).unique hc i
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] using he

abbrev OrbitCycle (C : ClassicalSpace V) (xs : DualPart) := RealClasses C xs →₀ ℤ

namespace RealClasses

def encode : OrbitCycle C xs →ₗ[ℤ] Cycle := lmapDomain ℤ ℤ label

def decode : Cycle →ₗ[ℤ] OrbitCycle C xs := lcomapDomain label injective

theorem encode_at (m : OrbitCycle C xs) (x : RealClasses C xs) :
    encode m (label x) = m x := mapDomain_apply_of_injective injective m x

theorem encode_injective : Function.Injective (encode (C := C) (xs := xs)) :=
  mapDomain_injective injective

theorem encode_single (h : RealElement C T) (hc : HasColumns T xs) :
    encode (single (ofMatrix h hc) 1) = basis (h.read xs.length) :=
  mapDomain_single

theorem decode_at (m : Cycle) (x : RealClasses C xs) :
    decode m x = m (label x) := rfl

theorem encode_over (hs : RowType C s 0) (m : OrbitCycle C xs) :
    Over s xs C.gradingSignature (encode m) := by
  intro v hv
  have hr : v ∈ Set.range (label (C := C) (xs := xs)) := by
    by_contra hn
    exact mem_support_iff.mp hv (mapDomain_of_notMem_range m v hn)
  obtain ⟨x,rfl⟩ := hr
  clear hv
  induction x using Quotient.inductionOn with
  | _ x =>
    obtain ⟨h,hc⟩ := x.prop
    exact ⟨h.read xs.length,rfl,h.read_typed hs _,h.read_signature hc.kill,h.read_shape hc⟩

/-- Decoding loses no coefficients on the specified real form
and shape. In particular this holds with negative coefficients. -/
theorem encode_decode (hs : RowType C s 0) {m : Cycle} (hm : Over s xs C.gradingSignature m) :
    encode (decode m : OrbitCycle C xs) = m := by
  refine mapDomain_comapDomain label injective m ?_
  rw [range hs]
  intro v hv
  obtain ⟨E,he,ht,hz,hc⟩ := hm v hv
  exact ⟨E,ht,fun i ↦ by rw [hc],hz,he⟩

end RealClasses
end BMSZ.Orbit
