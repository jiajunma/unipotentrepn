import CombUnipotent.Cartans.SpTable

/-! # The finite cross-action table on every odd orthogonal real form -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Cartans Orbit Symbols Continuation

variable {xs : DualPart} {p q b s r : ℕ} {G : Type} [Group G]

def Parameter.code (v : Parameter p q b) :
    Fin (p+1) × Fin (p+1) × Fin (p+1) × Fin (p+1) := by
  have ha := v.pos
  have hb := v.allowed.1.2.2
  exact (⟨v.t,by omega⟩,⟨v.a,by omega⟩,⟨v.c,by omega⟩,⟨v.d,by omega⟩)

instance : Finite (Parameter p q b) :=
  Finite.of_injective Parameter.code fun _ _ h ↦
    Parameter.ext (congrArg (fun z ↦ z.1.val) h) (congrArg (fun z ↦ z.2.1.val) h)
      (congrArg (fun z ↦ z.2.2.1.val) h) (congrArg (fun z ↦ z.2.2.2.val) h)

theorem compact_factor_sq (g : SignedPerm (Fin s)) :
    Wreath.factor true true g * Wreath.factor true true g = 1 := by
  change (ordinary true g.π * parity g) * (ordinary true g.π * parity g) = 1
  rw [mul_mul_mul_comm,ordinary_sq,parity_sq,one_mul]

theorem imaginary_sq {T A : Type} [Fintype T] (g : RealWeyl T A (Fin s) (Fin r)) :
    imaginary g * imaginary g = 1 := by
  rw [imaginary_eq,mul_mul_mul_comm,
    mul_mul_mul_comm (Wreath.factor true true g.1.2),compact_factor_sq,compact_factor_sq,
    one_mul,mul_one,eta_apply,← prod_mul_distrib]
  simp [g.1.1.1.val.sq]

variable (h : DualOrbit xs (root .B)) (hz : Form xs .B (p,q)) (i : Branch)
  (D : G ≃* integralPair xs .B) (e : ∀ x : Cartan p q, Coordinates xs ≃ x.axes)

@[instance_reducible] def allFinite : Fintype (AllOrbits e) := by
  have : Finite (AllOrbits e) :=
    Finite.of_injective (allParameters h e) (allParameters h e).injective
  exact Fintype.ofFinite _

variable {e} in
def rep (z : AllOrbits e) : Frame (e z.1) := z.2.out.out

theorem rep_orbit (z : AllOrbits e) : orbitOf e z.1 (rep z) = z := by
  change Sigma.mk z.1 (Quotient.mk _ (Quotient.mk _ z.2.out.out)) = z
  rw [Quotient.out_eq,Quotient.out_eq]

/-- Both integral Weyl factors of the odd orthogonal group already equal the full factors. -/
def orbitTable : OrbitTable G where
  ambient := IntegralWeyl (Bpart xs .B).I (Gpart xs .B).I
  incl := (integral xs).toMonoidHom.comp D.toMonoidHom
  inj := (integral xs).injective.comp D.injective
  C := AllOrbits e
  index := allFinite h e
  stab z := (rep z).Stab
  sign z := (imaginaryChar _ _ _ _).comp (rep z).conjugate
  quadratic z x := imaginary_sq ((rep z).conjugate x)

theorem orbitTerm (z : AllOrbits e) (g : G) : (orbitTable h D e).term z g =
    (rep z).orbitLine.induced.character (integral xs (D g)) := rfl

include hz in
theorem inactive (hf : Fits xs .B (p,q))
    (k : SourceIndex .B (reduced xs .B (p,q)))
    (hk : ¬(modelRow h i (reduced xs .B (p,q)) k).isSome)
    (g : integralPair xs .B) : sources h i (reduced xs .B (p,q)) k g = 0 := by
  have hb : (Bpart xs .B).S.rank ≠ (badSource .B k.1).rank := fun he ↦
    hk ((live h i (residual_rank h hz hf) k).mpr (he.symm.trans (rank_bad_part h)))
  rw [source_eval,sourceTrace,dite_eq_right hb]
  exact zero_mul _

include hz in
theorem table_B : (orbitTable h D e).Sources D h i (p,q) := by
  by_cases hf : Fits xs .B (p,q)
  · rw [OrbitTable.Sources,ite_eq_left hf]
    let := allFinite h e
    let j := crossList h hz hf i e
    refine ⟨fun z ↦ (j z).val,?_⟩
    intro k g
    refine CartanSp.sum_active j (fun z ↦ (orbitTable h D e).term z g)
      (fun l ↦ sources h i (reduced xs .B (p,q)) l (D g)) ?_
      (fun l hl ↦ inactive h hz i hf l hl _) k
    intro z
    rw [orbitTerm,frame_character h hz hf i,rep_orbit]
  · rw [OrbitTable.Sources,ite_eq_right hf]
    exact excluded h e hf

end BMSZ.Counting.CartanB
