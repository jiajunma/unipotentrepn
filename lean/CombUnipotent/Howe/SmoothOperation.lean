import CombUnipotent.Howe.SmoothLine

/-!
# Quadratic twists of the actual tower labels

The two signs of (3.16) act on all smooth isomorphism classes. We
identify their action on an arbitrary representative and keep track
of the character of the covering kernel.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots

variable {S : ClassicalGroup} {d : S.CoverData} {X : Action S.G}

theorem twist_cw (χ : UnitaryCharacter S.G) (a : CasselmanWallach d (operators X)) :
    CasselmanWallach d (operators (GoodTower.twist χ.val X)) := a.twist χ

theorem twist_genuine (χ : UnitaryCharacter S.G)
    (e : ∀ g, S.native.defining.data.rep g = 1 → χ.val g = 1)
    (h : Genuine S.native.defining (operators X)) :
    Genuine S.native.defining (operators (GoodTower.twist χ.val X)) := by
  intro hm g hg hn x
  change χ.val g • operators X g x = -x
  rw [e g hg,one_smul]
  exact h hm g hg hn x

def opChar (d : S.CoverData) (n : Bool) (e : Fin 2) : UnitaryCharacter S.G :=
  if e = 1 then signAt d n else UnitaryCharacter.trivial _

theorem op_kernel (d : S.CoverData) (n : Bool) (e : Fin 2)
    (g : S.G) (hg : S.native.defining.data.rep g = 1) :
    (opChar d n e).val g = 1 := by
  fin_cases e
  · rfl
  · exact sign_kernel d n g hg

def twisted_match {G : Type} [Group G] {Y Z : Action G} {χ : G →* ℂ}
    (i : CharacterIso Y Z χ) : Action.Match (GoodTower.twist χ Y) Z :=
  matchOfEquiv i.e i.comm

def match_twist {G : Type} [Group G] {Y Z : Action G} (χ : G →* ℂ)
    (m : Action.Match Y Z) : Action.Match (GoodTower.twist χ Y) (GoodTower.twist χ Z) := by
  refine matchOfEquiv (equivalence (X := Y) (Y := Z) m) ?_
  intro g x
  exact (map_smul (equivalence m) (χ g) (Y.act g x)).trans
    (congrArg (fun v ↦ χ g • v) (intertwines m g x))

variable (P : Choices) (s : Kind) (z : Signs) (n : Bool) (e : Fin 2)

def op : CharacterOp (tower P) s z :=
  if e = 1 then
    GoodTower.character (T := tower P) atlas (signAt (cover s z) n).val
      (sign_square (cover s z) n) (fun _ h ↦ twist_cw _ h)
  else GoodTower.identity (tower P) s z

theorem op_value : (op P s z n e).χ = (opChar (cover s z) n e).val := by
  fin_cases e <;> rfl

theorem op_zero : (op P s z n 0).perm = Equiv.refl Index := rfl

theorem op_independent (P' : Choices) :
    (op P s z n e).perm = (op P' s z n e).perm := by fin_cases e <;> rfl

variable {s z} {Y : Action (groupAt s z).G}

theorem op_tagged (a : CasselmanWallach (cover s z) (operators Y)) :
    (op P s z n e).perm (tag s z (label Y)) =
      tag s z (label (GoodTower.twist (opChar (cover s z) n e).val Y)) := by
  let m := chosen P a
  let i := (op P s z n e).model _ (tagged P a)
  have t := TypeAPacket.compose (match_twist _ m) (twisted_match i)
  erw [op_value] at t
  exact (member P _ (((op P s z n e).cw _).mp (tagged P a))).2.symm.trans
    (congrArg (tag s z) (label_eq t).symm)

theorem op_genuine {x : Index} (a : x ∈ (tower P).cw s z)
    (h : Genuine (groupAt s z).native.defining (operators ((tower P).rep s z x))) :
    Genuine (groupAt s z).native.defining
      (operators ((tower P).rep s z ((op P s z n e).perm x))) := by
  have m := twisted_match ((op P s z n e).model x a)
  erw [op_value] at m
  exact genuine_match m (twist_genuine _ (op_kernel (cover s z) n e) h)

end BMSZ.Howe.SmoothTower
