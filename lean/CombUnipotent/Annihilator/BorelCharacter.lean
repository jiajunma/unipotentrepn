import CombUnipotent.Annihilator.HighestVector

/-! # Characters of a Borel are recovered by restriction to the Cartan -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag
open Module LieModule Wall
open scoped Classical

variable {D : LieData} (B : Flag D)
open LieAlgebra
attribute [local instance] BMSZ.Counting.Continuation.AV.Flag.cartan

/-- Use the ambient action on the Borel, to compare generalized zero spaces. -/
def borelCartan : LieSubmodule ℂ B.h D.L where
  toSubmodule := B.b.toSubmodule
  lie_mem := fun {H _} h ↦ B.b.lie_mem' (B.le H.prop) h

theorem character (χ : Dual ℂ B.b) (hχ : ∀ X Y : B.b, χ ⁅X,Y⁆ = 0) :
    χ = (χ.comp B.intoBorel).comp B.pr := by
  let U := B.borelCartan
  let f : Dual ℂ U := χ - (χ.comp B.intoBorel).comp B.pr
  have kill (X : B.h) (x : U) : f ⁅X,x⁆ = 0 := by
    change χ ⁅B.intoBorel X,(⟨x.val,x.prop⟩ : B.b)⁆ -
      χ (B.intoBorel (B.pr ⁅B.intoBorel X,(⟨x.val,x.prop⟩ : B.b)⁆)) = 0
    rw [hχ,B.bracket,map_zero,map_zero,sub_self]
  suffices hf : ⊤ ≤ LinearMap.ker f by
    ext x
    exact sub_eq_zero.mp (show f ⟨x.val,x.prop⟩ = 0 from hf (Submodule.mem_top (x := (⟨x.val,x.prop⟩ : U))))
  rw [← LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top ℂ B.h U)]
  apply iSup_le
  intro φ x hx
  change f x = 0
  by_cases h : φ = 0
  · subst φ
    have hz : x.val ∈ rootSpace B.h 0 :=
      map_genWeightSpace_le (χ := (0 : B.h → ℂ)) U.incl ⟨x,hx,rfl⟩
    rw [rootSpace_zero_eq] at hz
    let X : B.h := ⟨x.val,hz⟩
    change χ (B.intoBorel X) - χ (B.intoBorel (B.pr (B.intoBorel X))) = 0
    rw [show B.pr (B.intoBorel X) = X from B.fixes X,sub_self]
  obtain ⟨X,hX⟩ := Function.ne_iff.mp h
  change φ X ≠ 0 at hX
  let A := toEnd ℂ B.h U X - φ X • (1 : Module.End ℂ U)
  have power (n : ℕ) : f ((A ^ n) x) = (-φ X)^n * f x := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_mul]
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp]
      change f (⁅X,(A^n) x⁆ - φ X • (A^n) x) = _
      rw [map_sub,kill,map_smul,smul_eq_mul,ih,zero_sub,pow_succ',mul_assoc,neg_mul]
  obtain ⟨n,hn⟩ := (mem_genWeightSpace _ _ _).mp hx X
  have he := power n
  change (A ^ n) x = 0 at hn
  rw [hn,map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hX))

theorem eigen_character {M : Fibre D.U} {χ : Dual ℂ B.b} {v : M.V} (hv : v ≠ 0)
    (he : ∀ X : B.b, M.d (D.gen X.val) v = χ X • v) :
    ∀ X Y : B.b, χ ⁅X,Y⁆ = 0 := by
  intro X Y
  have h : χ ⁅X,Y⁆ • v = 0 := by
    rw [← he]
    change M.d (D.gen ⁅X.val,Y.val⁆) v = 0
    rw [commutator_action,he Y,he X,map_smul,map_smul,he X,he Y,smul_comm,sub_self]
  exact (smul_eq_zero.mp h).resolve_right hv

end BMSZ.Counting.Continuation.AV.Flag
