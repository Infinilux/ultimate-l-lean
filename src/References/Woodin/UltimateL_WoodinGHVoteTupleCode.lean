import UltimateL_WoodinGHVoteObFiber

/-! The code of the free real parameters is fixed before the input
presentation. Only the candidate answer varies in the second coordinate. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

include real in
theorem gh_tuple_code {k} (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R) :
    ∃ c, M.mem c R ∧ ∃ V : M.Domain → Fin k → M.Domain, GhVariables (M := M) w V ∧ V c = v := by
  obtain ⟨p,q,coords⟩ := gh_coordinates Z real
  induction k with
  | zero =>
    obtain ⟨I,fi,_⟩ := fn0_identity_l K w
    exact ⟨I,(real.2 I).mpr (fn0_function_l K fi),fun _ => v,fun i => i.elim0,rfl⟩
  | succ k ih =>
    obtain ⟨c,cr,V,names,eq⟩ := ih (fun i => v i.succ) (fun i => vr i.succ)
    obtain ⟨b,bf,left,right⟩ := coords.2.2 c (v 0)
      (fn0_of_function_l K ((real.2 _).mp cr)) (fn0_of_function_l K ((real.2 _).mp (vr 0)))
    refine ⟨b,(real.2 _).mpr (fn0_function_l K bf),_,gh_variables_push Z real coords names,?_⟩
    rw [left,right,eq]
    exact funext (Fin.cases rfl (fun _ => rfl))

def GhQueryCode (w R c : M.Domain) {k} (v : Fin k → M.Domain) : Prop :=
  M.mem c R ∧ ∃ l, M.IsSetFunctionFromTo J l w w ∧ Od_d l ∧
    ∃ (V : M.Domain → Fin (k+1) → M.Domain) (q : M.Domain → M.Domain),
      GhVariables (M := M) w V ∧ GhRealName (M := M) w q ∧
      (∀ y, M.mem y R → ∃ z, Fn0_d w w z ∧ Re_d J l z c ∧ q z = y) ∧
      ∀ z, Fn0_d w w z → Re_d J l z c → V z = Fin.cases (q z) v

include real in
theorem gh_query_code {k} (v : Fin k → M.Domain) (vr : ∀ i, M.mem (v i) R) :
    ∃ c, GhQueryCode Z w R c v := by
  obtain ⟨c,cr,V,names,eq⟩ := gh_tuple_code Z real v vr
  obtain ⟨l,h,d,ol,oh⟩ := gh_od_clocks Z real.1
  obtain ⟨p,rp,lp⟩ := gh_coordinate Z real d.1 ol
  obtain ⟨q,rq,hq⟩ := gh_coordinate Z real d.2.1 oh
  refine ⟨c,cr,l,d.1,ol,fun z => Fin.cases (q z) (V (p z)),q,?_,rq,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact rq
    | succ i => exact gh_real_comp Z real (names i) rp
  · intro y yr
    obtain ⟨z,zr,s⟩ := gh_split_pair Z real cr yr
    have zf := fn0_of_function_l K ((real.2 z).mp zr)
    obtain ⟨left,right⟩ := gh_split_eq Z real.1 ⟨l,h,d,lp z zf,hq z zf⟩ s
    exact ⟨z,zf,left ▸ lp z zf,right⟩
  · intro z zf left
    have same : p z = c := re_unique_l J Z.1 (lp z zf) left
    exact congrArg (fun u : Fin k → M.Domain => (Fin.cases (q z) u : Fin (k+1) → M.Domain))
      ((congrArg V same).trans eq)

#print axioms gh_tuple_code
#print axioms gh_query_code
end UltimateL.Intro.RankMarker
