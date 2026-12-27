import CombUnipotent.Analysis.PrincipalWittMatrix

/-!
# Real and pure imaginary quaternionic coordinates
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Witt Plane Polar

structure Axis (d : ℕ) where
  sign : ℝ
  put : Coord d →ₗ[ℝ] Quat
  get : Quat → Coord d
  cont : Continuous get
  read : ∀ z, get (put z) = z
  condition : ∀ z, adj (put z) = -(sign • put z)
  write : ∀ q, adj q = -(sign • q) → put (get q) = q
  isometry : ∀ z, size (put z) = sqLen z

def realAxis : Axis 1 where
  sign := -1
  put := {
    toFun := fun z ↦ center (z 0)
    map_add' := by intro x y; exact center_add _ _
    map_smul' := by intro a x; simp [center,Complex.real_smul]
  }
  get := fun q _ ↦ q.1.re
  cont := by fun_prop
  read z := by
    ext i
    rw [Subsingleton.elim i 0]
    rfl
  condition z := by simp [adj_center]
  write q h := self_adj (by simpa using h)
  isometry z := by simp [size,center,sqLen]

def imag (z : Coord 3) : Quat := (⟨0,z 0⟩,⟨z 1,z 2⟩)

def imagRead (q : Quat) : Coord 3 := ![q.1.im,q.2.re,q.2.im]

theorem norm_formula (x : ℂ) : ‖x‖ ^ 2 = x.re^2 + x.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

def imagAxis : Axis 3 where
  sign := 1
  put := {
    toFun := imag
    map_add' := by
      intro x y
      apply Prod.ext <;> apply Complex.ext <;> simp [imag]
    map_smul' := by
      intro a x
      apply Prod.ext <;> apply Complex.ext <;> simp [imag]
  }
  get := imagRead
  cont := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [imagRead] <;> fun_prop
  read z := by
    ext i
    fin_cases i <;> rfl
  condition z := by
    change adj (imag z) = -((1:ℝ) • imag z)
    apply Prod.ext <;> apply Complex.ext <;> simp [adj,imag]
  write q h := by
    have he := congrArg (fun a : Quat ↦ a.1.re) h
    simp [adj] at he
    change imag (imagRead q) = q
    apply Prod.ext <;> apply Complex.ext <;> simp [imag,imagRead]
    linarith
  isometry z := by
    change size (imag z) = _
    simp [size,imag,norm_formula,sqLen,Fin.sum_univ_succ]

variable {d : ℕ} (P : Axis d)

def herm (x y : ℝ) (z : Quat) : Mat := ((center x,z),(adj z,center y))

def Axis.embed (v : X d) := herm v.1 v.2.1 (P.put v.2.2)

def Axis.extract (A : Mat) : X d := (A.1.1.1.re,A.2.2.1.re,P.get A.1.2)

theorem Axis.extract_cont : Continuous P.extract :=
  (Complex.continuous_re.comp continuous_fst.fst.fst).prodMk
    ((Complex.continuous_re.comp continuous_snd.snd.fst).prodMk
      (P.cont.comp continuous_fst.snd))

theorem Axis.left (v : X d) : P.extract (P.embed v) = v := by
  simp [extract,embed,herm,center,P.read]

theorem Axis.injective : Function.Injective P.embed := Function.LeftInverse.injective P.left

theorem Axis.base_eq : P.embed base = unit := by simp [embed,base,unit,herm,center,adj_zero,e]

theorem herm_star (x y : ℝ) (z : Quat) : starM (herm x y z) = herm x y z := by
  simp [starM,herm,adj_adj,adj_center]

theorem Axis.self (v : X d) : starM (P.embed v) = P.embed v := herm_star _ _ _

theorem Axis.embed_add (v w : X d) : P.embed (v+w) = P.embed v + P.embed w := by
  simp [embed,herm,center_add,adj_add,Prod.mk_add_mk]

theorem Axis.embed_smul (a : ℝ) (v : X d) : P.embed (a • v) = a • P.embed v := by
  simp only [embed,herm,Prod.smul_fst,Prod.smul_snd,center_eq,smul_eq_mul,map_smul,
    adj_smul,Prod.smul_mk,smul_smul]

theorem recover_herm {A : Mat} (h : starM A = A) :
    A = herm A.1.1.1.re A.2.2.1.re A.1.2 := by
  have h₁ : adj A.1.1 = A.1.1 := congrArg (fun M : Mat ↦ M.1.1) h
  have h₂ : adj A.2.2 = A.2.2 := congrArg (fun M : Mat ↦ M.2.2) h
  have h₃ : adj A.1.2 = A.2.1 := congrArg (fun M : Mat ↦ M.2.1) h
  rw [herm,self_adj h₁,self_adj h₂,h₃]

end BMSZ.Analysis.Principal.Model.QMat
