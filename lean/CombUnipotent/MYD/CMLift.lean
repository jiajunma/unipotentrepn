import CombUnipotent.MYD.OrthogonalTests

/-!
# C and metaplectic lifts on cycles, Section 11.5

The character is evaluated using the source signature before truncation.
The second exponent in (11.25) uses the same genuine marking as (9.32).
-/

/-- Corrected (11.25). -/
def RootType.cmExponent (γ : RootType) (s : ℤ × ℤ) : ℤ :=
  if γ = .M then (s.1 - s.2 + 1) / 2 else (s.1 - s.2) / 2

namespace ACResult
variable {L : ACResult} {γ : RootType} {n k : ℤ} {s : ℤ × ℤ}

/-- Add a diagonal first pair and apply the character. -/
def cmAugment (L : ACResult) (j k : ℤ) : ACResult :=
  L.map fun r ↦ (r.1, ILS.charTwistCM (ILS.augment (k,k) r.2) j)

theorem cmAugment_ne (L : ACResult) (j k : ℤ) :
    L.cmAugment j k ≠ [] ↔ L ≠ [] := by simp [cmAugment]

theorem cmAugment_inj (j k : ℤ) {R : ACResult} (h : (L.cmAugment j k).Perm (R.cmAugment j k)) :
    L.Perm R := by
  let f : ℤ × ILS → ℤ × ILS := fun r ↦ (r.1, (r.2.charTwistCM j).tail)
  simpa [cmAugment,List.map_map,Function.comp_def,f,ILS.charTwistCM_involutive,ILS.augment]
    using h.map f

theorem cm_singleton (hm : γ = .C ∨ γ = .M) (c : ℤ) (E : ILS)
    (n : ℤ) (e w : Fin 2) :
    let F := E.innerPreTwist w
    AC.step [(c,E)] γ n n e w = (F.thetaLiftToCMTerms n).map
      (fun G ↦ (c,G.charTwistCM (γ.cmExponent E.sign))) := by
  dsimp only
  have hs := E.innerPreTwist_sign w
  have he : AC.step [(c,E)] γ n n e w = AC.step [(c,E.innerPreTwist w)] γ n n 0 0 := by
    rcases hm with rfl|rfl <;> by_cases hw : w = 1 <;>
      simp [AC.step,twistBD,ILS.innerPreTwist,hw]
  rw [he]
  rcases hm with rfl|rfl <;>
    simp [AC.step,thetaLift,ILS.thetaLift,ILS.thetaLift_DC,ILS.thetaLift_BM,
      RootType.cmExponent,hs,List.map_map,Function.comp_def]

/-- Data common to the whole source list. -/
def CMData (L : ACResult) (s : ℤ × ℤ) (n k : ℤ) : Prop :=
  ∀ r ∈ L, ILS.sign r.2 = s ∧ n - (ILS.sign r.2).1 - (ILS.firstColSign r.2).2 = k ∧
    n - (ILS.sign r.2).2 - (ILS.firstColSign r.2).1 = k

theorem cm_standard_cycle (hm : γ = .C ∨ γ = .M) (hd : L.CMData s n k) (hk : 0 ≤ k)
    (e w : Fin 2) :
    AC.step L γ n n e w = cmAugment (L.pre w) (γ.cmExponent s) k := by
  induction L with
  | nil => simp [AC.step,twistBD,thetaLift,pre,cmAugment]
  | cons r L ih =>
    obtain ⟨hs,ha,hb⟩ := hd r List.mem_cons_self
    rw [show r :: L = [r] ++ L from rfl, step_append,
      ih (fun t hr ↦ hd t (List.mem_cons_of_mem _ hr)), cm_singleton hm r.1 r.2]
    have hh : (ILS.innerPreTwist r.2 w).thetaLiftToCMTerms n =
        [ILS.augment (k,k) (ILS.innerPreTwist r.2 w)] := by
      simp only [ILS.thetaLiftToCMTerms,ILS.innerPreTwist_sign,ILS.innerPreTwist_firstColSign,
        ha,hb,ge_iff_le,hk,and_self,↓reduceIte]
    simp only [hh,hs,cmAugment,pre,List.map_append,List.map_cons,List.map_nil]

theorem cm_split_cycle (hm : γ = .C ∨ γ = .M) (hd : L.CMData s n (-1)) (e : Fin 2) :
    (AC.step L γ n n e 0).Perm ((L.truncPlus.cmAugment (γ.cmExponent s) 0) ++
      L.truncMinus.cmAugment (γ.cmExponent s) 0) := by
  induction L with
  | nil => simp [AC.step,twistBD,thetaLift,truncPlus,truncMinus,cmAugment]
  | cons r L ih =>
    obtain ⟨hs,ha,hb⟩ := hd r List.mem_cons_self
    have ht := ih (fun t hr ↦ hd t (List.mem_cons_of_mem _ hr))
    have hp (A B : ACResult) : (A ++ B).truncPlus = A.truncPlus ++ B.truncPlus :=
      List.filterMap_append
    have hn (A B : ACResult) : (A ++ B).truncMinus = A.truncMinus ++ B.truncMinus :=
      List.filterMap_append
    rw [show r :: L = [r] ++ L from rfl, step_append,cm_singleton hm r.1 r.2,
      hp,hn,ILS.cutPlus_singleton,ILS.cutMinus_singleton]
    simp only [show ILS.innerPreTwist r.2 0 = r.2 by rfl,ILS.split_terms ha hb,hs,
      cmAugment,List.map_append,List.map_map,Function.comp_def]
    refine (List.Perm.append_left _ ht).trans ?_
    simp only [cmAugment,List.append_assoc]
    exact List.Perm.append_left _ (by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm)

end ACResult

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {b : ℕ} {υ ρ : PBP} {wp : PPSet}

theorem cm_data (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M)
    (k : υ.IsDescent ρ) :
    (ρ.cycle (wp.descend υ.γ)).CMData (↑ρ.signature.1,↑ρ.signature.2)
      υ.signature.1 (cmParameter b dp υ.γ) :=
  fun r hr ↦ ⟨(ρ.cycle_valid_sign _ r hr).2,cm_parameter h ht hm k r hr⟩

theorem cm_standard (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M)
    (k : υ.IsDescent ρ) (hn : υ.depth ≠ 0) (he : b ≠ first dp) :
    υ.cycle wp = ACResult.cmAugment ((ρ.cycle (wp.descend υ.γ)).pre wp.epsilon)
      (υ.γ.cmExponent (↑ρ.signature.1,↑ρ.signature.2)) (standardParameter (b :: dp) υ.γ) := by
  have hd := cm_data h ht hm k
  rw [cmParameter,ite_eq_right he] at hd
  rw [k.cycle_step hn,← υ.signature_balanced hm,ite_eq_left hm]
  exact ACResult.cm_standard_cycle hm hd (by omega) _ _

theorem cm_split (h : OrbitInput (b :: dp) υ.γ)
    (ht : (υ,wp) ∈ extended (b :: dp) υ.γ) (hm : υ.γ = .C ∨ υ.γ = .M)
    (k : υ.IsDescent ρ) (hn : υ.depth ≠ 0) (he : b = first dp) :
    let L := ρ.cycle (wp.descend υ.γ)
    let j := υ.γ.cmExponent (↑ρ.signature.1,↑ρ.signature.2)
    (υ.cycle wp).Perm (L.truncPlus.cmAugment j 0 ++ L.truncMinus.cmAugment j 0) := by
  have hd := cm_data h ht hm k
  rw [cmParameter,ite_eq_left he] at hd
  rw [k.cycle_step hn,← υ.signature_balanced hm,ite_eq_left hm,cm_tie_primitive h ht hm he]
  exact ACResult.cm_split_cycle hm hd _

end DualPart
