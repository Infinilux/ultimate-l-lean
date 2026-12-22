import UltimateL_TdGroundSound
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection

/-! # Restriction to a closed set preserves the entire pool and all large sections -/
namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem restrict_measured_tree {w P Q F T U W L : M.Domain}
    (hw : M.IsOmega w) (pair : M.IsCartesianProduct I Q w P)
    (ws : Fseq_space_d I w w W) (space : Fseq_space_d I w Q F) (tree : Tree_d F T)
    (exactness : ∀ x, Fn0_d w w x →
      (Tp_projection_d I w w Q F T x ↔ Td_measured_projection_d w P Q T U x)) :
    ∃ S, Tree_d F S ∧ ∀ x, Fn0_d w w x →
      (Tp_projection_d I w w Q F S x ↔ Branch_d W L x ∧ Tp_projection_d I w w Q F T x) ∧
      (Tp_projection_d I w w Q F S x ↔ Td_measured_projection_d w P Q S U x) := by
  let zf := Z
  obtainₛ S,law := ⟪q ∈ T | ∀ n ∈ w, ∀ s v b, Fn0_d(n,w,s) → Fn0_d(n,P,v) →
    Fn0_d(n,Q,b) → Td_zip_d(s,v,b) → b ⊆ q → s ∈ L⟫
  have tr : Tree_d F S := by
    refine ⟨fun q h => tree.1 _ ((law q).mp h).1,?_⟩
    intro q h b bf bq
    obtain ⟨qt,ok⟩ := (law q).mp h
    exact (law b).mpr ⟨tree.2 _ qt _ bf bq,fun n nw s v a fs fv fa zip ab =>
      ok n nw s v a fs fv fa zip fun z hz => bq _ (ab z hz)⟩
  refine ⟨S,tr,?_⟩
  intro x fx
  have keep (br : Branch_d W L x) {t u q : M.Domain}
      (tx : M.MemberSubset t x) (zip : Td_zip_d t u q) (qt : M.mem q T) : M.mem q S := by
    refine (law q).mpr ⟨qt,?_⟩
    intro n nw s v b fs fv fb zb bq
    have st := ((Td_zip_d.subset_l Z fs fv fb zb zip).mp bq).1
    exact br s ((ws s).mpr ⟨n,nw,fn0_function_l K fs⟩) fun p hp => tx _ (st _ hp)
  have proj : Tp_projection_d I w w Q F S x ↔ Branch_d W L x ∧ Tp_projection_d I w w Q F T x := by
    rw [tp_zip_branch_l Z pair fx,tp_zip_branch_l Z pair fx]
    constructor
    · rintro ⟨v,b,fv,fb,zip,path⟩
      refine ⟨?_,v,b,fv,fb,zip,fun t tf tb => ((law _).mp (path _ tf tb)).1⟩
      intro s sw sx
      obtain ⟨n,nw,fs⟩ := (ws s).mp sw
      have vf := fn0_function_l K fv
      have bf := fn0_function_l K fb
      obtain ⟨u,fu,cu,_⟩ := ds_prefix_l I Z hw vf nw
      obtain ⟨q,fq,cq,_⟩ := ds_prefix_l I Z hw bf nw
      have qs := path q ((space q).mpr ⟨n,nw,fq⟩) ((ds_restrict_iff_l I fq bf.1).mp cq)
      exact ((law q).mp qs).2 n nw s u q (fn0_of_function_l K fs) (fn0_of_function_l K fu)
        (fn0_of_function_l K fq) (zip.restrict_l Z
          ((ds_restrict_iff_l I fs (fn0_function_l K fx).1).mpr sx) cu cq) fun _ h => h
    · rintro ⟨br,v,b,fv,fb,zip,path⟩
      refine ⟨v,b,fv,fb,zip,?_⟩
      intro q qf qb
      obtain ⟨n,nw,fq⟩ := (space q).mp qf
      have xf := fn0_function_l K fx
      obtain ⟨t,ft,ct,_⟩ := ds_prefix_l I Z hw xf nw
      obtain ⟨u,_,cu,_⟩ := ds_prefix_l I Z hw (fn0_function_l K fv) nw
      exact keep br ((ds_restrict_iff_l I ft xf.1).mp ct) (zip.restrict_l Z ct cu
          ((ds_restrict_iff_l I fq (fn0_function_l K fb).1).mpr qb)) (path q qf qb)
  refine ⟨proj,?_,fun a => a.branch_l Z C hw pair space fx⟩
  intro h
  obtain ⟨br,old⟩ := proj.mp h
  obtain ⟨N,fn,sec,coh,complete⟩ := (exactness x fx).mp old
  refine ⟨N,fn,?_,coh,complete⟩
  intro n nw
  obtain ⟨E,μ,X,t,nm,em,dom,ft,tx,test⟩ := sec n nw
  refine ⟨E,μ,X,t,nm,em,dom,ft,tx,?_⟩
  intro v
  refine (test v).trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨q,qt,fq,zip⟩
    exact ⟨q,keep br tx zip qt,fq,zip⟩
  · rintro ⟨q,qs,fq,zip⟩
    exact ⟨q,((law q).mp qs).1,fq,zip⟩

end UltimateL.Sealing.Measure
