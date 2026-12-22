import UltimateL_ExtendLabels
import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.Ord.IncreasingCover
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # Finite work at one internal stage of the response play -/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

open UltimateL.Sealing.Levy
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω W Q S J β V f n L : M.Domain} (hw : M.IsOmega ω)
    (high : Levy Z ω β J Q S)

set_predicate Served / served_m (Q S L H p) in M :=
  ⟪∀ D ∈ L, dense_set_sat_l(Q,S,Q,D) →
    ∃ t ∈ H, t ∈ Q ∧ t ∈ D ∧ t ⊆ p⟫

set_predicate Batch / batch_m (ω Q S p L) in M using I, Z.1 :=
  ⟪∃ q ∈ Q, p ⊆ q ∧ ∃ H, H ⊆ Q ∧ Finite_d(ω,H) ∧ Served(Q,S,L,H,q)⟫

set_predicate CloseStep / closeStep_m (f n L H) in M :=
  ⟪∀ s y, rd_entry0_sat_l(s,y,f) →
    (∀ a ∈ s, ∃ i ∈ n, ∃ x ∈ L, kpair0_sat_l(a,i,x)) → y ∈ H⟫

include hw high in
theorem serve_finite {p : M.Domain} (hp : M.mem p Q) (fin : Finite_d I ω L) :
    Batch Z ω Q S p L := by
  let ρ : Env M 4 := ⟨fun i => [ω,Q,S,p].get i,fun _ => p⟩
  let φ : UnarySchema 4 := {code := closedₛ
    (batch_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest)}
  have sat x : φ.denote ρ x ↔ Batch Z ω Q S p x :=
    batch_sat_l Z (ρ.push x) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
  apply (sat L).mp
  refine ZF.finite_ind_l I Z hw φ ρ ?_ ?_ L fin
  · intro e he
    exact (sat e).mpr ⟨p,hp,fun _ h => h,e,fun x hx => (he x hx).elim,
      ZF.finite_empty_l I Z hw he,fun x hx => (he x hx).elim⟩
  · intro X a Y _ ih ins
    obtain ⟨q,hq,pq,H,sub,hf,ok⟩ := (sat X).mp ih
    apply (sat Y).mpr
    by_cases dense : Dense_set_d M Q S Q a
    · obtain ⟨r,hr,ra⟩ := dense.2 q hq (not_self hq Z)
      have qr := ((high.order _ _).mp hr.2.2).2.2
      obtain ⟨K,add⟩ := KP.exists_insert (ZF.modelsKP Z) H r
      refine ⟨r,hr.1,fun x hx => qr x (pq x hx),K,?_,ZF.finite_insert_l I Z hw hf add,?_⟩
      · intro x hx
        exact ((add x).mp hx).elim (sub x) (fun h => h.symm ▸ hr.1)
      · intro D hd d
        rcases (ins D).mp hd with h | rfl
        · obtain ⟨t,ht,tq,td,le⟩ := ok D h d
          exact ⟨t,(add t).mpr (.inl ht),tq,td,fun x hx => qr x (le x hx)⟩
        · exact ⟨r,(add r).mpr (.inr rfl),hr.1,ra,fun _ h => h⟩
    · refine ⟨q,hq,pq,H,sub,hf,?_⟩
      intro D hd d
      exact ok D (((ins D).mp hd).resolve_right fun e => dense (e ▸ d)) d

include hw in
theorem close_finite (hn : M.mem n ω) (fin : Finite_d I ω L)
    (fn : M.IsSetFunctionFromTo I f V W) :
    ∃ Y, M.MemberSubset Y W ∧ Finite_d I ω Y ∧ CloseStep (M := M) f n L Y := by
  obtain ⟨B,prod⟩ := ZF.exists_cartesianProduct Z I n L
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z B
  have nf : Finite_d I ω n :=
    ⟨n,hn,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have pf := ZF.finite_power_l Z I hw (ZF.finite_product_l I Z hw nf fin prod) pow
  obtainₛ A,ha := ⟪s ∈ Q | s ∈ V⟫
  have fa := ZF.finite_subset_l I Z pf (show M.MemberSubset A Q from fun s hs => ((ha s).mp hs).1)
  obtainₛ Y,hy := ⟪y ∈ W | ∃ s ∈ A, rd_entry0_sat_l(s,y,f)⟫
  refine ⟨Y,fun y h => ((hy y).mp h).1,?_,?_⟩
  · let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
    let φ : BinarySchema 1 := {code := closedₛ (entry_m (.bound 1) .newest (.bound 2))}
    have sat x y : φ.denote ρ x y ↔ Entry_d M x y f :=
      entry_sat_l M Z.1 ((ρ.push x).push y) (.bound 1) .newest (.bound 2)
    refine ZF.finite_defined_image_l I Z hw fa φ ρ ?_ ?_ ?_
    · intro s hs
      obtain ⟨y,_,sy⟩ := fn.2.2 s ((ha s).mp hs).2
      exact ⟨y,(sat s y).mpr sy⟩
    · exact fun s _ y z sy sz => fn.1.2 _ _ _ ((sat _ _).mp sy) ((sat _ _).mp sz)
    · intro y
      refine (hy y).trans ⟨fun ⟨_,s,hs,sy⟩ => ⟨s,hs,(sat _ _).mpr sy⟩,?_⟩
      rintro ⟨s,hs,sy⟩
      exact ⟨fn.output_mem_of_pairMember ((sat _ _).mp sy),s,hs,(sat _ _).mp sy⟩
  · intro s y sy ss
    exact (hy y).mpr ⟨fn.output_mem_of_pairMember sy,s,(ha s).mpr
      ⟨(pow s).mpr (fun a h => (prod a).mpr (ss a h)),fn.input_mem_of_pairMember sy⟩,sy⟩

end UltimateL.Intro.WeakCollapse
