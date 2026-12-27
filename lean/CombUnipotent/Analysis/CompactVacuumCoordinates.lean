import CombUnipotent.Analysis.CompactVacuumEvolution

/-! # The adapted coordinates on the minus-i polarization -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}


namespace Fock
open Matrix

variable {l : ℕ}

def complexL (l : ℕ) : Module.End ℂ (CPhase l) where
  toFun y p := if p.2 then y (p.1,false) else -y (p.1,true)
  map_add' _ _ := by funext ⟨i,b⟩; cases b <;> simp [add_comm]
  map_smul' _ _ := by funext ⟨i,b⟩; cases b <;> simp

theorem complexL_inc (x : Phase l) : complexL l (inc x) = -inc (turn l x) := by
  funext ⟨i,b⟩; cases b <;> simp [complexL]

theorem complexL_act (F : Adapted C l) (v : CPhase l) :
    F.e (complexL l v) = C.L (F.e v) := by
  rw [← Symplectic.split v,map_add (complexL l),map_smul (complexL l),complexL_inc,complexL_inc]
  simp only [map_add,map_neg,map_smul,F.quarter,neg_neg]

/-- These are the coefficients of the directions q minus i p. -/
def modes (l : ℕ) : (Fin l → ℂ) →ₗ[ℂ] CPhase l where
  toFun z p := if p.2 then z p.1 else -Complex.I * z p.1
  map_add' _ _ := by funext ⟨i,b⟩; cases b <;> simp [mul_add]
  map_smul' _ _ := by funext ⟨i,b⟩; cases b <;> simp [mul_left_comm]

theorem modes_L (z : Fin l → ℂ) : complexL l (modes l z) = (-Complex.I) • modes l z := by
  funext ⟨i,b⟩
  cases b <;> simp [complexL,modes,← mul_assoc]

theorem modes_of_L (v : CPhase l) (h : complexL l v = (-Complex.I) • v) :
    modes l (fun i ↦ v (i,true)) = v := by
  funext ⟨i,b⟩
  cases b
  · exact (congrFun h (i,true)).symm
  rfl

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {d : C.IsHoweDual D}

def coordinates (F : Adapted (C.howeSpace D d) l) :
    (Fin l → ℂ) ≃ₗ[ℂ] C.polarization D where
  toFun z := ⟨F.e (modes l z), by
    rw [C.mem_polarization_iff_eigen]
    change (C.howeSpace D d).L (F.e _) = _
    rw [← complexL_act,modes_L,map_smul]⟩
  invFun f i := F.e.symm f.val (i,true)
  left_inv z := by simp only [LinearEquiv.symm_apply_apply];rfl
  right_inv f := by
    apply Subtype.ext
    have h : (C.howeSpace D d).L f.val = (-Complex.I) • f.val :=
      (C.mem_polarization_iff_eigen D _).mp f.property
    have he : complexL l (F.e.symm f.val) = (-Complex.I) • F.e.symm f.val := by
      apply F.e.injective
      rw [complexL_act,F.e.apply_symm_apply,map_smul,F.e.apply_symm_apply,h]
    exact (congrArg F.e (modes_of_L _ he)).trans (F.e.apply_symm_apply f.val)
  map_add' x y := Subtype.ext (map_add (F.e.toLinearMap.comp (modes l)) x y)
  map_smul' c x := Subtype.ext (map_smul (F.e.toLinearMap.comp (modes l)) c x)

omit [FiniteDimensional ℂ W] in
theorem det_coordinates (F : Adapted (C.howeSpace D d) l)
    (k : C.realGroup) (r : D.realGroup) (hk : k.val ∈ C.compactGroup) (hr : r.val ∈ D.compactGroup)
    (M : Matrix (Fin l) (Fin l) ℂ)
    (he : ∀ z x, F.e (modes l (M *ᵥ z)) x = (r⁻¹).val (F.e (modes l z) (k.val x))) :
    M.det = LinearMap.det (inverse d k r hk hr) := by
  rw [← Matrix.det_mulVecLin]
  exact det_of_equiv (coordinates F) (fun z ↦ Subtype.ext (LinearMap.ext (he z)))

end Fock
end BMSZ.Analysis.Symplectic.Two
