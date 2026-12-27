import CombUnipotent.Analysis.IntegralThetaUpper

/-! # Compact action on an associated graded representation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers.Good
open Module

variable {V X G K D : Type*} [Group G] [Group K] [Fintype D]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {F : Layers V X} {P : Paths V G D} {i : K →* G} {t : G → X →L[ℂ] X}

def sequence (h : Good P i t F) (k : K) : Module.End ℂ F.sections where
  toFun z := ⟨fun n ↦ t (i k) (z.val n),by
    obtain ⟨N,hn⟩ := z.prop.2
    exact ⟨fun n ↦ h.stable n k _ (z.prop.1 n),N,fun n hl ↦ by simp only [hn n hl,map_zero]⟩⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ map_smul _ _ _

def graded (h : Good P i t F) (k : K) : Module.End ℂ F.Gr :=
  F.lower.mapQ F.lower (h.sequence k) (fun _ hz n ↦ h.stable n k _ (hz n))

def compact (h : Good P i t F) (k : K) : F.Gr →+ F.Gr :=
  (h.graded k).toAddMonoidHom

variable (h : Good P i t F)

theorem graded_mk (k : K) (z : F.sections) :
    h.graded k (F.lower.mkQ z) = F.lower.mkQ (h.sequence k z) := rfl

theorem compact_one (x : F.Gr) : h.compact 1 x = x := by
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  apply congrArg F.lower.mkQ
  exact Subtype.ext <| funext fun n ↦ by
    change t (i 1) (z.val n) = _
    rw [map_one,h.one]

theorem compact_mul (k l : K) (x : F.Gr) : h.compact (k*l) x = h.compact k (h.compact l x) := by
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  apply congrArg F.lower.mkQ
  exact Subtype.ext <| funext fun n ↦ by
    change t (i (k*l)) (z.val n) = _
    rw [map_mul,h.mul]
    rfl

variable {κ : K → Coordinate V → Coordinate V}
  (hd : ∀ k a x, t (i k) (F.act a x) = F.act (κ k a) (t (i k) x))

include hd in
theorem graded_symbol (k : K) (a : Coordinate V) (z : F.Gr) :
    h.graded k (F.symbol a z) = F.symbol (κ k a) (h.graded k z) := by
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective z
  rw [symbol_mk,graded_mk,graded_mk,symbol_mk]
  apply congrArg F.lower.mkQ
  apply Subtype.ext
  funext n
  cases n with
  | zero => exact map_zero _
  | succ n => exact hd _ _ _

include hd in
theorem semilinear (k : K) (p : Poly V) (x : F.Gr) :
    h.graded k (p • x) = MvPolynomial.rename (κ k) p • h.graded k x := by
  rw [F.smul_eq,F.smul_eq]
  induction p using MvPolynomial.induction_on generalizing x with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p a hp => simp [Symbol.linear,hp,h.graded_symbol hd]

include hd in
theorem preserves {I : Ideal (Poly V)}
    (hi : ∀ k p, p ∈ I → MvPolynomial.rename (κ k) p ∈ I) :
    Preserves h.compact I :=
  fun k p hp ↦ ⟨_,hi k p hp,h.semilinear hd k p⟩

end BMSZ.Analysis.SectionTen.Moment.Layers.Good
