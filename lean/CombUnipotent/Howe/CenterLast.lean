import CombUnipotent.Howe.CenterPfaffian

/-!
# Diagonal reflection and the two parts of the center

An automorphism carrying a highest coefficient to the one with
last coordinate negated fixes all indices. Its action on the
Pfaffian is detected by restriction to a single affine line.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open Theory Theory.GoodOscillator Theory.Paper.Howe BMSZ.Howe.CenterTransfer
open Theory.GoodCoinvariant Theory.GoodParameter Theory.GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open BMSZ.Howe.CenterIndex
variable {D : LocalData} {M : Models} {s : Kind} {z : Orbit.Signs} {f : RealForm D M s z}
  (u : AtGroup f)

def ReflectsLast (σ : f.R ≃ₐ[ℂ] f.R) : Prop :=
  ∀ (l : List ℂ) (t : ℂ), l.length + 1 = f.base.sig.dim/2 →
    ∀ F : Dual ℂ f.R, Highest u.roots (l ++ [t]) F →
      Highest u.roots (l ++ [-t]) (F.comp σ.toLinearMap)

variable {u} {σ : f.R ≃ₐ[ℂ] f.R}

theorem ReflectsLast.fixes (h : ReflectsLast u σ) (hp : 0 < f.base.sig.dim/2) (i : f.Z) :
    σ (f.F.inv i).val = (f.F.inv i).val := by
  apply sub_eq_zero.mp
  apply whole_separation u (Central.onCenter σ (f.F.inv i) - f.F.inv i)
  intro l hl F hf
  obtain ⟨l,t,rfl⟩ : ∃ a b, l = a ++ [b] :=
    ⟨_,_,(List.dropLast_append_getLast (show l ≠ [] by
      intro e; rw [e,List.length_nil] at hl;omega)).symm⟩
  rw [List.length_append,List.length_singleton] at hl
  change F (σ (f.F.inv i).val - (f.F.inv i).val) = 0
  rw [map_sub,sub_eq_zero,f.input]
  change F.comp σ.toLinearMap (f.center.incl i) = _
  rw [(h l t hl F hf).eval u.harishChandra (by simpa using hl),
    hf.eval u.harishChandra (by simpa using hl)]
  simp [Center.eval]

theorem odd_line {p : ℂ → ℂ} (hp : p ∈ polynomials) (hs : ∀ t, p t ^ 2 = t ^ 2) :
    p (-1) ≠ p 1 := by
  have he : Set.Infinite {t | p t = t} ∨ Set.Infinite {t | p t = -t} := by
    by_contra! h
    have e : (Set.univ : Set ℂ).Finite := (h.1.union h.2).subset fun t _ ↦
      sq_eq_sq_iff_eq_or_eq_neg.mp (hs t)
    exact Set.infinite_univ e
  rcases he with h|h
  · have e := infinite_eq hp variable_mem h
    rw [e];norm_num
  have e : p = fun t ↦ -t := infinite_eq hp (polynomials.neg_mem variable_mem) h
  rw [e];norm_num

theorem ReflectsLast.moves (h : ReflectsLast u σ)
    (ht : (s = .D ∨ s = .Dstar) ∧ f.base.sig.dim ≠ 0)
    (hp : 0 < f.base.sig.dim/2) : σ f.F.w.val ≠ f.F.w.val := by
  let l := List.replicate (f.base.sig.dim/2 - 1) (1:ℂ)
  have hl : l.length + 1 = f.base.sig.dim/2 := by simp only [l,List.length_replicate];omega
  have hn (t : ℂ) : (l ++ [t]).length = f.base.sig.dim/2 := by simp [hl]
  choose E hE using fun t : ℂ ↦ u.evaluations (l ++ [t]) (hn t)
  let p (t : ℂ) := (E t).forward f.F.w.val
  have hf (t : ℂ) : Highest u.roots (l ++ [t]) (E t).forward := highest_of_projection _
  have hm : p ∈ polynomials :=
    forward_mem (T := u.roots) (u := fun t ↦ l ++ [t])
      (fun i ↦ coordinate_mem l [] i.val) E f.F.w.val
  have hs (t : ℂ) : p t ^ 2 = t ^ 2 := by
    unfold p
    rw [pfaffian_square u (hn t) (hf t),ite_eq_left ht]
    simp [l]
  intro he
  have hh := (h l 1 hl _ (hf 1)).unique (hf (-1))
  apply odd_line hm hs
  change (E (-1)).forward _ = _
  rw [← hh,LinearMap.comp_apply]
  exact congrArg (E 1).forward he

end BMSZ.Howe.CenterIndex
