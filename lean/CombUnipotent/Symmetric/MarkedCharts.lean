import CombUnipotent.Symmetric.MarkedNormal

/-!
# Orbit tables of marked involutions

The table takes the stabilizer of an arbitrary representative of every orbit.
The orbit bijection and the conjugating elements used in the comparison with
an induced module are constructed separately.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv MulAction OAI.Saxl
open BMSZ.Counting.Cartans (OrbitTable)
open scoped Classical

variable {n : ℕ} {x y : Marked n} {u : Bool} {A : Inducer n} {g : S n}

instance finite (n : ℕ) : Finite (Marked n) :=
  Finite.of_injective (fun x : Marked n ↦ (x.partner, x.plus)) fun _ _ h ↦
    Marked.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

theorem restrict_transport (h : y = g • x) (k : x.stab) (v : Bool) :
    y.restrict v (stabilizerEquivStabilizer h k) * g = g * x.restrict v k := by
  apply Equiv.ext
  intro i
  change y.part v (stabilizerEquivStabilizer h k) (g i) = g (x.part v k i)
  simp only [part, fixed_iff x y h.symm, stabilizerEquivStabilizer_apply, MulAut.conj_apply]
  split <;> simp

theorem sign_transport (h : y = g • x) (k : x.stab) (v : Bool) :
    y.imSign v (stabilizerEquivStabilizer h k) = x.imSign v k := by
  have he := congrArg signC (restrict_transport h k v)
  rw [map_mul, map_mul, mul_comm (signC g)] at he
  exact mul_right_cancel₀ (show signC g ≠ 0 by
    intro hz
    have := signC_mul_self g
    simp [hz] at this) he

def Realizes.equiv (d : x.Realizes u A) : A.K ≃* x.stab :=
  (MonoidHom.ofInjective A.inj).trans (MulEquiv.subgroupCongr d.subgroup)

theorem Realizes.equiv_val (d : x.Realizes u A) (a : A.K) : (d.equiv a).val = A.incl a := rfl

theorem Realizes.equiv_sign (d : x.Realizes u A) (a : A.K) : x.imSign u (d.equiv a) = A.χ a :=
  d.character a (d.equiv a).prop

variable (U : Marked n → Prop)

/-- Restrict orbit equivalence to the parameters in the specified family. -/
abbrev Classes :=
  Quotient (Setoid.comap (Subtype.val : Subtype U → Marked n) (orbitRel (S n) (Marked n)))

def orbitClass (a : Subtype U) : Classes U := Quotient.mk _ a

theorem class_eq (a b : Subtype U) :
    orbitClass U a = orbitClass U b ↔ a.val.profile = b.val.profile :=
  Quotient.eq.trans (orbit_iff b.val a.val)

theorem representative (a : Subtype U) :
    ∃ g : S n, g • a.val = (orbitClass U a).out.val :=
  mem_orbit_iff.mp (Quotient.exact (Quotient.out_eq (orbitClass U a)))

def table (v : Bool) : OrbitTable (S n) where
  ambient := S n
  incl := MonoidHom.id _
  inj := Function.injective_id
  C := Classes U
  index := Fintype.ofFinite _
  stab c := c.out.val.stab
  sign c := c.out.val.imSign v
  quadratic c := c.out.val.imSign_sq v

variable {U} {I : Type} (a : I → Subtype U)

def indices (hi : Function.Injective fun i ↦ (a i).val.profile)
    (hs : ∀ x : Subtype U, ∃ i, (a i).val.profile = x.val.profile) : I ≃ Classes U :=
  Equiv.ofBijective (fun i ↦ orbitClass U (a i)) (by
    refine ⟨fun i j h ↦ hi ((class_eq U _ _).mp h), ?_⟩
    rintro ⟨x⟩
    obtain ⟨i, h⟩ := hs x
    exact ⟨i, (class_eq U _ _).mpr h⟩)

variable {T : Cartans n}

/-- The shifts conjugate the standard stabilizers to the representatives chosen
by the quotient, preserving the sign on the relevant part of the alphabet. -/
def charts (p : T.I → Subtype U) (hi : Function.Injective fun i ↦ (p i).val.profile)
    (hs : ∀ x : Subtype U, ∃ i, (p i).val.profile = x.val.profile)
    (d : ∀ i, (p i).val.Realizes u (T.term i)) : Charts (table U u) T := by
  choose f hf using fun i ↦ representative U (p i)
  refine
    { full := Function.surjective_id
      indices := indices p hi hs
      stab := fun i ↦ ((d i).equiv.trans (stabilizerEquivStabilizer (hf i).symm)).toEquiv
      shift := f
      square := ?_
      sign := ?_ }
  · intro i k
    change (stabilizerEquivStabilizer (hf i).symm ((d i).equiv k)).val * f i =
      f i * (T.term i).incl k
    rw [stabilizerEquivStabilizer_apply, MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one,
      Realizes.equiv_val]
  · intro i k
    exact (sign_transport (hf i).symm ((d i).equiv k) u).trans ((d i).equiv_sign k)

end BMSZ.Counting.Symmetric.Marked
