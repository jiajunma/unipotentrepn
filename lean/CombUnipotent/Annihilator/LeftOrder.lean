import CombUnipotent.Annihilator.Generators
import CombUnipotent.Annihilator.FamilyAV

/-!
# Forward left order via the two-term twisting complex

Work with actual evaluation on the standard basis. On simples there is
no need to compute either a twisted character or its leading term.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Relation BMSZ.Theory.Annihilator
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace RootComplex
variable {a : R.simples} {r : RootLift a} {M : Fibre D.U} (C : RootComplex r Y M)
include C

theorem kernel_ann : M.ann ≤ C.kernel.ann := by
  intro u hu
  apply mem.mpr
  intro x
  apply C.injective
  rw [C.pull,mem.mp (D.innerStability _ _ r.inner r.lift _ _ hu),map_zero]

theorem cokernel_ann : M.ann ≤ C.cokernel.ann := by
  intro u hu
  apply mem.mpr
  intro x
  obtain ⟨v,rfl⟩ := C.surjective x
  have hx := D.localized r.f r.index r.nil C.data
  rw [C.push,mem.mp (hx (D.innerStability _ _ r.inner r.lift _ _ hu)),map_zero]

theorem euler_support (i : I) (hi : (irrBasis I).repr C.euler i ≠ 0) :
    M.ann ≤ (Y.obj i).ann := by
  rw [euler,map_sub,sub_apply,classOf,classOf,counted,counted] at hi
  by_cases h : i ∈ C.plus
  · exact C.cokernel_ann.trans (C.high.lower i h)
  have hm : i ∈ C.minus := by
    by_contra hn
    simp [List.count_eq_zero_of_not_mem h,List.count_eq_zero_of_not_mem hn] at hi
  exact C.kernel_ann.trans (C.low.lower i hm)

end RootComplex

namespace Standards
variable (Z : Standards R Y)

def ideal (ν : B.Weight) (w : R.weyl) := (Y.obj (Z.label (w.val ν))).ann

theorem primitive (c : Central R) (ho : CentreOrbits R) (ν : B.Weight) (w : R.weyl) :
    PrimitiveAt (c.χ ν) (Z.ideal ν w) := by
  rw [(ho c ν (w.val ν)).mpr ⟨w,rfl⟩]
  exact ⟨Z.head c _,_,Y.simple _,rfl⟩

/-- The class operator defined by the kernel and cokernel of localization
on individual simples. -/
def Twisting.op {Z : Standards R Y} {a : R.simples} (C : Z.Twisting a) :
    Module.End ℂ (KGroup I) :=
  (irrBasis I).constr ℂ (fun i ↦ (C.onSimple i).euler)

theorem Twisting.on_standard {Z : Standards R Y} {a : R.simples} (C : Z.Twisting a)
    (e : Z.TwistAdditivity) (v : Z.TwistVerma) (ν : B.Weight) :
    C.op (Z.verma ν) = Z.verma ((R.reflection a.val).val ν) := by
  rw [← v a C,e a C,verma,classOf,map_list_sum,List.map_map]
  simp [op,Function.comp_def]

theorem Twisting.stable {Z : Standards R Y} {a : R.simples} (C : Z.Twisting a)
    (J : TwoSidedIdeal D.U) :
    ∀ z ∈ basal (irrBasis I) {i | J ≤ (Y.obj i).ann},
      C.op z ∈ basal (irrBasis I) {i | J ≤ (Y.obj i).ann} := by
  apply basis_stable
  intro i hi j hj
  rw [op,Basis.constr_basis] at hj
  exact (show J ≤ (Y.obj i).ann from hi).trans ((C.onSimple i).euler_support j hj)

variable (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [D₁ : BMSZ.LocalAssumptions.Twisting Z]

include D₁ in
/-- On evaluation the ambient simple reflection acts by the Euler operator.
This follows by comparing the two maps on the Verma basis. -/
theorem left_euler (a : R.simples) (D' : Z.Twisting a) (q : Q.Q)
    (x : Coh (P.system c.χ lam)) :
    ((Z.basis P c lam).action (R.reflection a.val) x).val q = D'.op (x.val q) := by
  let ev : Coh (P.system c.χ lam) →ₗ[ℂ] KGroup I :=
    (chart (P.invariant c lam A.centre.2 T.invariantCharacters)).value q
  suffices ev.comp ((Z.basis P c lam).action (R.reflection a.val)) = D'.op.comp ev from
    DFunLike.congr_fun this x
  apply (Z.basis P c lam).b.ext
  intro u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,StandardBasis.action,left_apply]
  change ((Z.basis P c lam).b _).val q = D'.op (((Z.basis P c lam).b u).val q)
  rw [StandardBasis.value,StandardBasis.value,D'.on_standard D₁.additivity D₁.verma]
  rfl

variable [E : BMSZ.LocalAssumptions.RootImages R]

include D₁ in
theorem ideal_stable (q : Q.Q) (J : TwoSidedIdeal D.U) (g : R.weyl) :
    ∀ x : Coh (P.system c.χ lam),
      x.val q ∈ basal (irrBasis I) {i | J ≤ (Y.obj i).ann} →
      ((Z.basis P c lam).action g x).val q ∈ basal (irrBasis I) {i | J ≤ (Y.obj i).ann} := by
  have := A.geometry.finite
  let U := basal (irrBasis I) {i | J ≤ (Y.obj i).ann}
  refine Cartans.OrbitTable.generators_induction (R.generated A.geometry E.images)
    (fun g ↦ ∀ x : Coh (P.system c.χ lam), x.val q ∈ U →
      ((Z.basis P c lam).action g x).val q ∈ U) ?_ ?_ ?_ g
  · rintro _ ⟨a,rfl⟩ x hx
    obtain ⟨E⟩ := D₁.existence a
    rw [Z.left_euler P c lam a E]
    exact E.stable J _ hx
  · intro x hx
    rw [map_one]
    exact hx
  · intro u v hu hv x hx
    rw [map_mul]
    exact hu _ (hv x hx)

variable [N : BMSZ.LocalAssumptions.VermaNumbers Z]

include D₁ N in
theorem left_edge (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (he : edge (V := Coh (P.system c.χ lam))
      (Z.basis P c lam).action (Z.irreducible P c lam) u v) :
    Z.ideal (lam+q.val) u ≤ Z.ideal (lam+q.val) v := by
  obtain ⟨g,hg⟩ := he
  let J := Z.ideal (lam+q.val) u
  let x := Z.irreducible P c lam u
  let y := (Z.basis P c lam).action g x
  have hx : x.val q ∈ basal (irrBasis I) {i | J ≤ (Y.obj i).ann} := by
    unfold x
    rw [Z.eq_3_5 P c lam _ _ hr hd]
    exact basic (irrBasis I) (show J ≤ (Y.obj (Z.label (u.val (lam+q.val)))).ann from le_rfl)
  have hy := Z.ideal_stable P c lam q J g x hx
  have hv : Z.read P c lam q v y ≠ 0 := by
    have e : Z.read P c lam q v = (Z.irreducible P c lam).coord v := by
      rw [irreducible,Z.same P c lam _ q _ (Q.regular lam A.geometry).choose_spec.2 hr hd,
        Z.atRegular_coord]
    rw [e]
    exact hg
  exact (in_basal (irrBasis I) _ _).mp hy (Z.label (v.val (lam+q.val))) hv

include D₁ N in
/-- The forward half of left order at every regular dominant point. -/
theorem left_le (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (he : reach (V := Coh (P.system c.χ lam))
      (Z.basis P c lam).action (Z.irreducible P c lam) u v) :
    Z.ideal (lam+q.val) u ≤ Z.ideal (lam+q.val) v := by
  induction he with
  | refl => exact le_rfl
  | tail _ e h => exact h.trans (Z.left_edge P c lam q hr hd _ _ e)

include D₁ N in
theorem cell_ann (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (u v : R.weyl)
    (he : v ∈ Z.leftCell P c lam u) :
    Z.ideal (lam+q.val) u = Z.ideal (lam+q.val) v :=
  le_antisymm (Z.left_le P c lam q hr hd _ _ he.1) (Z.left_le P c lam q hr hd _ _ he.2)

include D₁ N in
theorem stable_left (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (S : Set (Dual ℂ D.L)) (g : R.weyl) :
    ∀ x ∈ Y.CohS S P c lam, (Z.basis P c lam).action g x ∈ Y.CohS S P c lam := by
  rw [Z.cutoff_span P c lam S q hr hd]
  apply basis_stable (V := Coh (P.system c.χ lam)) (b := Z.irreducible P c lam)
  intro i hi j hj
  exact (D.pbw.antitone (Z.left_edge P c lam q hr hd i j ⟨g,hj⟩)).trans hi


end Standards
end BMSZ.Counting.Continuation.AV
