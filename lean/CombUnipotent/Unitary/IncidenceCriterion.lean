import CombUnipotent.Unitary.StringRealization
import CombUnipotent.Unitary.TensorLift
import CombUnipotent.Unitary.TowerDefect

/-! # Exact incidence of two signed diagrams at a unitary step -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

open scoped TensorProduct

namespace Moment
variable {a : ℕ} {xs : DualPart} {E F : SYD} {c : Bool}

/-- A witness is an ordinary Hermitian tensor. The input orbit is
read at the small moment for the smooth dual rule, and at the
negative small moment for the printed rule. -/
def Incident (c : Bool) (a : ℕ) (xs : DualPart) (F E : SYD) : Prop :=
  ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : AddCommGroup W) (_ : Module ℂ W)
    (_ : FiniteDimensional ℂ V) (_ : FiniteDimensional ℂ W)
    (Q : Hermitian V) (R : Hermitian W) (z : V ⊗[ℂ] W)
    (X : Adjoint Q (top Q R z)) (Y : Adjoint R (bottom Q R z)),
    HasColumns (top Q R z) (a::xs) ∧ finrank ℂ W = xs.sum ∧
    X.read (a::xs).length = F ∧ (if c then Y.read xs.length else Y.neg.read xs.length) = E

theorem Incident.necessary (h : Incident c a xs F E) :
    F.cols = a::xs ∧ Profile.source c F = E := by
  obtain ⟨V,W,_,_,_,_,_,_,Q,R,z,X,Y,ht,hd,rfl,rfl⟩ := h
  refine ⟨X.shape ht,?_⟩
  have hm := moments Q R z
  unfold Profile.source
  split
  · exact hm.signed_source X Y ht hd
  · exact (hm.opposite_source X Y ht hd).symm

private theorem transport [FiniteDimensional ℂ V] {S : Module.End ℂ V}
    (he : S = T) (X : Adjoint Q T) (Y : Adjoint Q S) (n : ℕ) :
    Y.read n = X.read n := by subst S; rfl

theorem of_operator [FiniteDimensional ℂ V] (X : Adjoint Q T) (ht : HasColumns T (a::xs))
    (hF : X.read (a::xs).length = F) (c : Bool) :
    Incident c a xs F (Profile.source c F) := by
  obtain ⟨R,z,hz,Y⟩ := realize Q X
  have hd : finrank ℂ (range T) = xs.sum := by
    have h₁ := ht 1
    rw [powerRank,pow_one] at h₁
    exact h₁
  have ht' : HasColumns (top Q R z) (a::xs) := hz.symm ▸ ht
  have X' : Adjoint Q (top Q R z) := hz.symm ▸ X
  have hF' : X'.read (a::xs).length = F := (transport hz X X' _).trans hF
  refine ⟨V,range T,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,Q,R,z,X',Y,ht',hd,hF',?_⟩
  have hm := moments Q R z
  rw [← hF',Profile.source]
  split
  · exact (hm.signed_source X' Y ht' hd).symm
  · exact hm.opposite_source X' Y ht' hd

theorem incident_iff : Incident c a xs F E ↔ F.cols = a::xs ∧ Profile.source c F = E := by
  refine ⟨Incident.necessary,?_⟩
  rintro ⟨hc,rfl⟩
  have hc' := String.columns F
  rw [hc] at hc'
  refine of_operator (String.model _) hc' ?_ c
  have hn : (a::xs).length = F.length := by
    rw [← hc]
    exact len_cols F
  rw [hn,String.realize]

end Moment

end BMSZ.TypeA.Induction
