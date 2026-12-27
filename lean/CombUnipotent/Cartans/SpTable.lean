import CombUnipotent.Cartans.SpBalanced
import CombUnipotent.Cartans.SpRepresentatives
import CombUnipotent.Cartans.SourceLayout

/-! # The orbit table on both symplectic series -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Cartans Orbit Symbols Continuation

variable {m : Bool} {xs : DualPart} {s : Analysis.Kind}
  {H : Type} [Group H] {w : Signs}

/-- Finite Theorem 4.5 input. The ambient group is the full cross group.
The actual integral group enters only through the restriction homomorphism. -/
def orbitTable (m : Bool) (D : H ≃* integralPair xs s)
    (e : ∀ x : Forms (AxisB xs s) (AxisG xs s), AxisB xs s ⊕ AxisG xs s ≃ x.coords) :
    OrbitTable H where
  ambient := Cross (AxisB xs s) (AxisG xs s)
  incl := (restrict xs s).comp D.toMonoidHom
  inj := restrict_injective.comp D.injective
  C := All m e
  index := allFinite m e
  stab z := (rep z).Stab
  sign z := (imSign _ _ _).comp (rep z).conjugate
  quadratic z x := imSign_sq ((rep z).conjugate x)

theorem orbitTerm (D : H ≃* integralPair xs s)
    (e : ∀ x : Forms (AxisB xs s) (AxisG xs s), AxisB xs s ⊕ AxisG xs s ≃ x.coords)
    (z : All m e) (g : H) : (orbitTable m D e).term z g =
      (rep z).orbitLine.induced.character (restrict xs s (D g)) := rfl

theorem sum_active {A K : Type} [Fintype A] {live : K → Prop}
    (j : A ≃ {k // live k}) (f : A → ℂ) (r : K → ℂ)
    (hf : ∀ z, f z = r (j z).val) (hr : ∀ k, ¬live k → r k = 0) (k : K) :
    (∑ z with (j z).val = k, f z) = r k := by
  by_cases hk : live k
  · let x := j.symm ⟨k,hk⟩
    have hx : (j x).val = k := congrArg Subtype.val (j.apply_symm_apply _)
    rw [sum_eq_single x, hf, hx]
    · intro z hz hn
      exact (hn (j.injective (Subtype.ext ((mem_filter.mp hz).2.trans hx.symm)))).elim
    · intro hn
      exact (hn (mem_filter.mpr ⟨mem_univ _,hx⟩)).elim
  · rw [hr k hk]
    apply sum_eq_zero
    intro z hz
    exact (hk ((mem_filter.mp hz).2 ▸ (j z).property)).elim

theorem table_C (h : DualOrbit xs (root .C)) (hw : Form xs .C w) (i : Branch)
    (D : H ≃* integralPair xs .C)
    (e : ∀ x : Forms (AxisB xs .C) (AxisG xs .C), AxisB xs .C ⊕ AxisG xs .C ≃ x.coords) :
    (orbitTable false D e).Sources D h i w := by
  obtain ⟨hf,he⟩ := balanced h hw (Or.inl rfl)
  rw [OrbitTable.Sources,ite_eq_left hf,he]
  let := allFinite false e
  let j := (crossOrbits false e).trans (indicesC _ _)
  refine ⟨fun z ↦ (j z).val,?_⟩
  intro k g
  refine sum_active j (fun z ↦ (orbitTable false D e).term z g)
    (fun l ↦ sources h i (signature xs .C) l (D g)) ?_ (fun l hl ↦ inactive_C h i l hl _) k
  intro z
  rw [orbitTerm,frame_C h i,rep_entry]
  rfl

theorem table_M (h : DualOrbit xs (root .M)) (hw : Form xs .M w) (i : Branch)
    (D : H ≃* integralPair xs .M)
    (e : ∀ x : Forms (AxisB xs .M) (AxisG xs .M), AxisB xs .M ⊕ AxisG xs .M ≃ x.coords) :
    (orbitTable true D e).Sources D h i w := by
  obtain ⟨hf,he⟩ := balanced h hw (Or.inr rfl)
  rw [OrbitTable.Sources,ite_eq_left hf,he]
  let := allFinite true e
  let j := (crossOrbits true e).trans (indicesM _ _)
  refine ⟨fun z ↦ (j z).val,?_⟩
  intro k g
  refine sum_active j (fun z ↦ (orbitTable true D e).term z g)
    (fun l ↦ sources h i (signature xs .M) l (D g)) ?_ (fun l hl ↦ inactive_M h i l hl _) k
  intro z
  rw [orbitTerm,frame_M h i,rep_entry]
  rfl

end BMSZ.Counting.CartanSp
