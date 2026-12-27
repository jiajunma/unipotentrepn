import CombUnipotent.Cartans.QuatSigns

/-! # Comparison of a Cartan inducing line with the geometric stabilizer -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans
variable {I J K V W : Type} [Group V] [Group W] [Fintype I] [Fintype J]

/-- The right action in paired coordinates, together with the change of
coordinates on the real stabilizer. The bottom block is the compact group. -/
structure Physical (I J : Type) [Fintype I] [Fintype J] (φ : V →* SignedPerm K)
    (χ : V →* ℂ) (L : Line W) where
  into : W →* FrameGroup I J K
  inj : Function.Injective into
  small : L.K ≃ H I × H J × V
  square (z : L.K) : into (L.incl z) = glue I J φ (small z)
  sign (z : L.K) : L.sign z = imaginary (I ⊕ J) χ (merge (small z))

namespace Physical

variable {φ : V →* SignedPerm K} {χ : V →* ℂ} {L : Line W} (P : Physical I J φ χ L)

theorem subgroup :
    (realMap (I ⊕ J) φ).range.comap ((block (letters I J K)).comp P.into) = L.incl.range := by
  rw [← Subgroup.comap_comap,stabilizer]
  ext x
  rw [Subgroup.mem_comap,MonoidHom.mem_range,MonoidHom.mem_range]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := P.small.surjective z
    exact ⟨y,P.inj ((P.square y).trans hz)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨P.small y,(P.square y).symm⟩

theorem return_sign (hf : Function.Injective φ) (z : L.K) (w : H (I ⊕ J) × V)
    (h : block (letters I J K) (P.into (L.incl z)) = realMap _ φ w) :
    L.sign z = imaginary _ χ w := by
  rw [P.square,glue_eq] at h
  rw [P.sign,real_inj _ hf h]

include P in
theorem quadratic (hχ : ∀ x, χ x * χ x = 1) (z : L.K) : L.sign z * L.sign z = 1 := by
  rw [P.sign]
  exact paired_sq _ hχ _

end Physical

namespace Rows
variable {G Z : Type} [Group G] [Finite W] [Fintype Z]
  (ι : G →* W) (hi : Function.Injective ι) (L : Z → Line W)
  (hq : ∀ z x, (L z).sign x * (L z).sign x = 1)

def index (z : Z) : (L z).K ≃* (L z).incl.range := MonoidHom.ofInjective (L z).inj

def table : OrbitTable G where
  ambient := W
  incl := ι
  inj := hi
  C := Z
  stab z := (L z).incl.range
  sign z := (L z).sign.comp (index L z).symm.toMonoidHom
  quadratic z x := hq z ((index L z).symm x)

theorem term (z : Z) (g : G) :
    (table ι hi L hq).term z g = (L z).induced.character (ι g) := by
  symm
  apply congrFun (CrossAction.transport _ _ _ _ (index L z).toEquiv 1 ?_ ?_)
  · intro x
    rw [mul_one,one_mul]
    rfl
  · intro x
    erw [line_char,line_char]
    exact congrArg (L z).sign ((index L z).symm_apply_apply x)

theorem along [Finite G] (M : Line G) (e : G ≃* W) (x : W) :
    (M.along e.toMonoidHom e.injective).induced.character x =
      M.induced.character (e.symm x) := by
  erw [Line.along_char,CrossAction.along_iso e]
  rfl

end Rows

end BMSZ.Counting.CartanQ
