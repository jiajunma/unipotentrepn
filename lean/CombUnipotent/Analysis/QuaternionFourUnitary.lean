import CombUnipotent.Analysis.QuaternionFourReflection

/-! # Transitivity on the unit null vectors of a quaternionic skew space -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Hermitian

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {A : Datum X}
  (H : Hermitian A)

theorem difference (x y : X) (h : H.h x x = H.h y y) :
    H.h (x-y) (x-y) = H.h (x-y) x + adj (H.h (x-y) x) := by
  rw [← H.flip (x-y) x,H.left_sub,H.sub,H.sub,H.left_sub,h]
  abel

theorem correction {d q : Quat} (he : mul d q = e) :
    mul (mul (adj q) (d+adj d)) q = q + adj q := by
  have h := congrArg adj he
  rw [adj_mul,QMat.adj_e] at h
  rw [mul_add_right,h,mul_add_left,← mul_assoc',he,mul_e,QMat.e_mul,add_comm]

theorem inverse_comm {d q : Quat} (he : mul d q = e) (he' : mul q d = e)
    (h : mul ii d = mul d ii) : mul ii q = mul q ii := by
  calc
    _ = mul q (mul d (mul ii q)) := by rw [mul_assoc',he',QMat.e_mul]
    _ = _ := by rw [mul_assoc' d,← h,← mul_assoc' ii,he,mul_e]

variable [FiniteDimensional ℝ X]

/-- A reflection carrying the first vector to the second and fixing
every vector orthogonal to both. -/
theorem move_plus (x y : X) (hx : Plus A x) (hy : Plus A y) (h : H.h x x = H.h y y) :
    ∃ k : A.K, k.val x = y ∧ ∀ z, H.h x z = 0 → H.h y z = 0 → k.val z = z := by
  by_cases he : x = y
  · exact ⟨1,he,fun _ _ _ ↦ rfl⟩
  let p := x-y
  let d := H.h p x
  have hp : Plus A p := by unfold Plus p; rw [map_sub,map_sub,hx,hy]
  have he₁ : H.h p p = d + adj d := H.difference x y h
  have hne : d ≠ 0 := by
    intro e₁
    rw [e₁,QMat.adj_zero,add_zero] at he₁
    exact he (sub_eq_zero.mp (H.positive he₁))
  obtain ⟨q,hq,hq'⟩ := inverse d hne
  have hcomm : mul ii q = mul q ii := by
    apply inverse_comm hq hq'
    rw [← H.commute hp x,hx,H.right]
  have hi : mul (mul (adj q) (H.h p p)) q = q + adj q := by
    rw [he₁,correction hq]
  let k := H.lift (H.reflection p q) (H.reflection_iso hi)
    (fun v ↦ by rw [H.reflection_eq,H.reflection_eq,H.retract_J hp hcomm,map_sub])
    (fun a v ↦ by rw [H.reflection_eq,H.reflection_eq,H.retract_right,map_sub])
  refine ⟨k,?_,?_⟩
  · change x - A.R (mul q d) p = y
    rw [hq',H.R_e,sub_sub_cancel]
  · intro z hx' hy'
    change z - A.R (mul q (H.h (x-y) z)) p = z
    rw [H.left_sub,hx',hy',sub_zero,QMat.mul_zero,H.R_zero,sub_zero]

omit [FiniteDimensional ℝ X] in
theorem unit_ii (x : X) (hx : A.dot x x = 1) (hn : H.h x (A.J x) = 0) :
    H.h x (A.R ii (A.J x)) = 0 ∧ H.h (A.R ii (A.J x)) x = 0 ∧
      H.h (A.R ii (A.J x)) (A.R ii (A.J x)) = e := by
  have hh : H.h x x = e := by rw [H.self,hx,QMat.center_eq,one_smul]
  have he : H.h x (A.R ii (A.J x)) = 0 := by rw [H.right,hn,QMat.zero_mul]
  exact ⟨he,by rw [H.flip x,he,QMat.adj_zero],
    by rw [H.left,H.right,H.iso,hh,QMat.e_mul,adj_ii,mul_neg_left,ii_square,neg_neg]⟩

def first (A : Datum X) (x : X) := x - A.R ii (A.J x)
def second (A : Datum X) (x : X) := A.R jj (x + A.R ii (A.J x))

omit [FiniteDimensional ℝ X] in
include H in
theorem first_plus (x : X) : Plus A (first A x) := by
  unfold Plus first
  rw [map_sub,H.R_J,A.sq,map_neg,map_sub,H.R_mul,ii_square,H.R_neg,H.R_e]
  abel

omit [FiniteDimensional ℝ X] in
include H in
theorem second_plus (x : X) : Plus A (second A x) := by
  unfold Plus second
  have ij₂ : mul ii (mul jj ii) = jj := by simp [mul,ii,jj]
  rw [H.R_J,map_add,H.R_J,A.sq,map_neg,map_add,map_neg,H.R_mul,
    map_add,map_add,H.R_mul ii jj,H.R_mul ii jj,H.R_mul,ij₂,ij,H.R_neg]
  abel

omit [FiniteDimensional ℝ X] in
theorem orthogonal (x : X) (hx : A.dot x x = 1) (hn : H.h x (A.J x) = 0) :
    H.h (first A x) (first A x) = e + e ∧ H.h (second A x) (second A x) = e + e ∧
    H.h (first A x) (second A x) = 0 := by
  have hh : H.h x x = e := by rw [H.self,hx,QMat.center_eq,one_smul]
  obtain ⟨h₁,h₂,h₃⟩ := H.unit_ii x hx hn
  unfold first second
  constructor
  · simp only [H.left_sub,H.sub,h₁,h₂,h₃,hh]; abel
  constructor
  · rw [H.left,H.right]
    simp only [H.left_add,H.add,h₁,h₂,h₃,hh,zero_add,add_zero]
    rw [adj_jj,mul_neg_left,mul_add_left,QMat.e_mul,mul_add_right,jj_square]
    abel
  · rw [H.right]
    simp only [H.left_sub,H.add,h₁,h₂,h₃,hh,zero_add,add_zero,sub_self,QMat.zero_mul]

omit [FiniteDimensional ℝ X] in
include H in
theorem recover (x : X) : first A x - A.R jj (second A x) = x+x := by
  rw [first,second,H.R_mul,jj_square,H.R_neg,H.R_e]
  abel

theorem transitive (x y : X) (hx : A.dot x x = 1) (hy : A.dot y y = 1)
    (hn : H.h x (A.J x) = 0) (hn' : H.h y (A.J y) = 0) : ∃ k : A.K, k.val x = y := by
  obtain ⟨hx₁,hx₂,hx₃⟩ := H.orthogonal x hx hn
  obtain ⟨hy₁,hy₂,hy₃⟩ := H.orthogonal y hy hn'
  obtain ⟨u,hu,_⟩ := H.move_plus _ _ (H.first_plus x) (H.first_plus y) (hx₁.trans hy₁.symm)
  have hs : Plus A (u.val (second A x)) := by
    rw [Plus,← A.compact_J,← A.comm,H.second_plus]
  obtain ⟨v,hv,hfix⟩ := H.move_plus _ _ hs (H.second_plus y)
    ((H.compact ..).trans (hx₂.trans hy₂.symm))
  have hz : v.val (first A y) = first A y := by
    apply hfix
    · rw [← hu,H.compact,H.flip (first A x),hx₃,QMat.adj_zero]
    · rw [H.flip (first A y),hy₃,QMat.adj_zero]
  let k := v*u
  have h₁ : k.val (first A x) = first A y := (congrArg v.val hu).trans hz
  have h₂ : k.val (second A x) = second A y := hv
  have he := congrArg k.val (H.recover x)
  change k.val.val.1 (_ - _) = k.val.val.1 (_ + _) at he
  rw [map_sub,map_add] at he
  change k.val (first A x) - k.val (A.R jj (second A x)) = k.val x + k.val x at he
  rw [A.comm,h₁,h₂,H.recover] at he
  exact ⟨k,by
    have h := congrArg (fun z ↦ (2:ℝ)⁻¹ • z) he.symm
    simpa only [← two_smul ℝ,smul_smul,inv_mul_cancel₀ (two_ne_zero (α := ℝ)),one_smul] using h⟩

end BMSZ.Analysis.Principal.Model.Witt.Hermitian
