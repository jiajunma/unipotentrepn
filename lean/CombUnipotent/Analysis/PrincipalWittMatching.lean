import CombUnipotent.Analysis.PrincipalWittSplit

/-! # All forty-eight weight lines, including coincident weights -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three.Split
open Real Weights

def layers : (Fin 3 × Fin 2) ≃ Axes 1 2 2 where
  toFun p := ![Sum.inl (0,p.2,true),Sum.inr p.2,Sum.inl (0,p.2,false)] p.1
  invFun x := Sum.elim (fun a ↦ (if a.2.2 then 0 else 2,a.2.1)) (fun k ↦ (1,k)) x
  left_inv p := by rcases p with ⟨j,k⟩; fin_cases j <;> rfl
  right_inv x := by
    rcases x with ⟨i,j,b⟩|k
    · rw [Subsingleton.elim i 0]; cases b <;> rfl
    · rfl

def copies : (Fin 2 × Fin 2) ≃ Fin 4 := finProdFinEquiv

def swapRow (b : Bool) (i : Fin 3) := if b then i else i.rev

theorem swap_twice (b : Bool) (i : Fin 3) : swapRow b (swapRow b i) = i := by
  cases b <;> simp [swapRow]

def enumerate : (Index × Bool) ≃ (Axes 2 2 0 × Axes 1 2 2) where
  toFun p :=
    let k := copies.symm p.1.2.2
    (Sum.inl (p.1.1,k.1,p.2),layers (swapRow p.2 p.1.2.1,k.2))
  invFun p := Sum.elim (fun a ↦
    ((a.1,swapRow a.2.2 (layers.symm p.2).1,copies (a.2.1,(layers.symm p.2).2)),a.2.2))
    Fin.elim0 p.1
  left_inv p := by
    simp only [Sum.elim_inl,Equiv.symm_apply_apply,swap_twice,Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv p := by
    rcases p with ⟨⟨i,k,b⟩|z,j⟩
    · simp only [Sum.elim_inl,Equiv.symm_apply_apply,swap_twice,Prod.mk.eta,Equiv.apply_symm_apply]
    · exact Fin.elim0 z

theorem enumerate_value (t : Coord 2) (r : Coord 1) (p : Index × Bool) :
    Weights.axis t (enumerate p).1 + Weights.axis r (enumerate p).2 =
      pm (weights t (r 0) (index p.1)) p.2 := by
  rcases p with ⟨⟨i,j,k⟩,b⟩
  simp only [weights,torus,column,Pi.add_apply,index.symm_apply_apply]
  fin_cases j <;> cases b <;>
    simp [enumerate,layers,swapRow,Weights.axis,pm,Fin.rev] <;> ring

def rectify (w : Coord 24) : Equiv.Perm (Fin 24 × Bool) where
  toFun x := (x.1,if w x.1 < 0 then !x.2 else x.2)
  invFun x := (x.1,if w x.1 < 0 then !x.2 else x.2)
  left_inv x := by by_cases h : w x.1 < 0 <;> simp [h]
  right_inv x := by by_cases h : w x.1 < 0 <;> simp [h]

theorem rectify_value (w : Coord 24) (x : Fin 24 × Bool) :
    pm (w x.1) x.2 = pm |w (rectify w x).1| (rectify w x).2 := by
  rcases x with ⟨i,b⟩
  by_cases h : w i < 0
  · cases b <;> simp [rectify,pm,h,abs_of_neg]
  · simp [rectify,h,abs_of_nonneg (le_of_not_gt h)]

theorem matching (t : Coord 2) (r : Coord 1) :
    ∃ (a : Coord 8) (b : Coord 6), Nonempty (Spectrum 2 0 t a) ∧
      Nonempty (Spectrum 2 2 r b) ∧ Nonempty (Weights.Symplectic a (fun j ↦ (b j)⁻¹)
        (fun i ↦ |weights t (r 0) i|)) := by
  let f : Fin 8 ≃ Axes 2 2 0 := (Fintype.equivFinOfCardEq (axes_card 2 2 0)).symm
  let g : Fin 6 ≃ Axes 1 2 2 := (Fintype.equivFinOfCardEq (axes_card 1 2 2)).symm
  let a i := exp (Weights.axis t (f i))
  let b j := exp (Weights.axis r (g j))
  let sb : Spectrum 2 2 r b := ⟨g,fun _ ↦ rfl⟩
  let e := (enumerate.symm.trans (Equiv.prodCongr index (Equiv.refl Bool))).trans
    (rectify (weights t (r 0)))
  refine ⟨a,b,⟨f,fun _ ↦ rfl⟩,⟨sb⟩,⟨⟨fun _ ↦ abs_nonneg _,
    (Equiv.prodCongr f sb.dual.enum).trans e,?_⟩⟩⟩
  intro x
  rw [sb.dual.value]
  let p := enumerate.symm (f x.1,sb.dual.enum x.2)
  have he := enumerate_value t r p
  simp only [p,Equiv.apply_symm_apply] at he
  rw [show a x.1 = _ from (rfl : a x.1 = exp (Weights.axis t (f x.1))),← exp_add,he]
  exact congrArg exp (rectify_value _ (index p.1,p.2))

end BMSZ.Analysis.Principal.Model.Witt.Three.Split
