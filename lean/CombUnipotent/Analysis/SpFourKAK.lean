import CombUnipotent.Analysis.SpFourResidual


/-! # Cartan decomposition in the standard ordered chamber of Sp(2,2) -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.SpFour
open Witt Real
open QFour (fstVec E F dot_E)
open QMat (Sp Column pack)

def Sorted (t : Coord 2) : Prop := t 1 ≤ t 0 ∧ 0 ≤ t 1

def Double (g : G) (t : Coord 2) : Prop := ∃ k l : K, g = k.val * a t * l.val

def Bounded (g : G) (c : ℝ) : Prop :=
  ∀ x, dot (act g x) (act g x) ≤ c * dot x x

theorem Double.compact {g : G} {t : Coord 2} (h : Double g t) (u v : K) :
    Double (u.val * g * v.val) t := by
  obtain ⟨k,l,e⟩ := h
  exact ⟨u*k,l*v,by rw [e]; simp only [Subgroup.coe_mul,mul_assoc]⟩

theorem Double.strip {g : G} {t : Coord 2} (u v : K) (h : Double (u.val * g * v.val) t) :
    Double g t := by
  simpa only [Subgroup.coe_inv,← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using
    h.compact u⁻¹ v⁻¹

theorem Bounded.strip {g : G} {c : ℝ} (h : Bounded g c) (k l : K) :
    Bounded (k.val * g * l.val) c := by
  intro x
  rw [act_mul,act_mul,dot_compact]
  simpa only [dot_compact] using h (act l.val x)

theorem Double.bound {g : G} {t : Coord 2} (h : Double g t) {c : ℝ} (hc : Bounded g c) :
    Bounded (a t) c := by
  obtain ⟨k,l,rfl⟩ := h
  simpa only [Subgroup.coe_inv,← mul_assoc,inv_mul_cancel,one_mul,mul_inv_cancel_right] using
    hc.strip k⁻¹ l⁻¹

theorem block_double (g h : Sp) :
    Double (block (g,h)) ![QMat.sp.radial g,QMat.sp.radial h] := by
  obtain ⟨u,v,hu⟩ := QMat.kak .symplectic g
  obtain ⟨m,n,hm⟩ := QMat.kak .symplectic h
  refine ⟨⟨_,block_compact u m⟩,⟨_,block_compact v n⟩,?_⟩
  change block (g,h) = block (u.val,m.val) * block (QMat.sp.a (QMat.sp.radial g),
    QMat.sp.a (QMat.sp.radial h)) * block (v.val,n.val)
  rw [← block_mul,← block_mul]
  exact congrArg block (Prod.ext hu hm)

theorem second_growth {t : Coord 2} {s : ℝ} (h : Bounded (a t) ((exp s)^2)) :
    t 1 ≤ s := by
  let x : Space := (0,fstVec)
  have hx : dot x x = 1 := by
    change QMat.dot 0 0 + QMat.dot fstVec fstVec = 1
    rw [add_comm]
    exact dot_E
  have he : act (a t) x = exp (t 1) • x := by
    simp [act_a,x,fstVec]
  have hi := h x
  rw [he] at hi
  change datum.dot (exp (t 1) • x) (exp (t 1) • x) ≤ _ at hi
  rw [datum.dot_smul] at hi
  change (exp (t 1))^2 * dot x x ≤ _ at hi
  rw [hx,mul_one,mul_one,pow_two,pow_two,← exp_add,← exp_add,exp_le_exp] at hi
  linarith

theorem decompose (g : G) : ∃ t : Coord 2, Sorted t ∧ Double g t := by
  obtain ⟨x,t,ht,hx,hs,hc,hb⟩ := datum.singular g
  rcases ht.eq_or_lt with ht|ht
  · exact ⟨0,⟨le_rfl,le_rfl⟩,⟨g,hc ht.symm⟩,1,by rw [a_zero,mul_one,Subgroup.coe_one,mul_one]⟩
  obtain ⟨k,l,he,hj⟩ := normalize_pair g E x t ht dot_E (show datum.dot E (J E) = 0 by
    rw [← show (form E (J E)).1.re = datum.dot E (J E) from QFour.spaceForm.re E (J E)]
    rw [form,QFour.form_E]
    simp [J,J₂,E,fstVec]) hx hs
  let z := k.val * g * l.val
  have hf : act z F = exp (-t) • F := by
    change act z (J E) = exp (-t) • J E at hj
    rw [show J E = F by rfl] at hj
    exact hj
  obtain ⟨b,hz⟩ := remove_axis (g := z) he hf
  have hd : Double g ![t,QMat.sp.radial b] := by
    apply Double.strip k l
    change Double z _
    rw [hz]
    simpa only [QMat.sp.radial_a ht.le] using block_double (QMat.sp.a t) b
  exact ⟨_,⟨second_growth (hd.bound hb),QMat.sp.radial_nonneg _⟩,hd⟩

def coord (g : G) : Coord 2 := (decompose g).choose

theorem sorted (g : G) : Sorted (coord g) := (decompose g).choose_spec.1

theorem kak (g : G) : ∃ k l : K, g = k.val * a (coord g) * l.val := (decompose g).choose_spec.2

theorem coord_nonneg (g : G) (i : Fin 2) : 0 ≤ coord g i := by
  obtain ⟨h,h'⟩ := sorted g
  fin_cases i
  · exact h'.trans h
  · exact h'

theorem coord_order (g : G) : coord g 1 ≤ coord g 0 := (sorted g).1

end BMSZ.Analysis.Principal.Model.SpFour
