import UltimateL_WoodinGHLocalScaleSeed
import UltimateL_WoodinGHSteelFiniteAttempt

/-! Uniformize the *tree*, not the witnesses: move Steel's test point to the
first projection coordinate. The finite compatible trials are unchanged.
The tree's ordinal definition need not use the point being tested. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w N X q T κ Q B p z DP H S WP V W : M.Domain}

include Z in
private theorem trial_on_prefix {k s b : M.Domain} (hw : M.IsOmega w) (kw : M.mem k w)
    (cut : M.IsRestrictionOf J s z k) (sf : Fn0_d k w s) (zf : Fn0_d w w z) :
    Gh72Trial (M:=M) w N X q T κ Q B p s k b ↔ Gh72Trial (M:=M) w N X q T κ Q B p z k b := by
  have sz := (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K zf).1).mp cut
  have lift {n v : M.Domain} (nk : M.mem n k) (vf : Fn0_d n w v) (vz : M.MemberSubset v z) :
      M.MemberSubset v s := by
    intro d dv
    obtain ⟨j,jn,e,_,je⟩ := vf.1 d dv
    obtain ⟨l,le,ls⟩ := (cut.2 j e).mpr
      ⟨((hw.isOrdinal K).mem kw).transitive n nk j jn,d,je,vz d dv⟩
    exact kpair_unique_l M Z.1 le je ▸ ls
  constructor
  · rintro ⟨G,gx,A,u,ga,uf,record,run⟩
    refine ⟨G,gx,A,u,ga,uf,record,?_⟩
    intro n m v a U D l j suc vf vz af az vu ad nl mj
    exact run n m v a U D l j suc vf (lift (uf.bound_l nl).1 vf vz)
      af (lift (uf.bound_l mj).1 af az) vu ad nl mj
  rintro ⟨G,gx,A,u,ga,uf,record,run⟩
  refine ⟨G,gx,A,u,ga,uf,record,?_⟩
  intro n m v a U D l j suc vf vs af as' vu ad nl mj
  exact run n m v a U D l j suc vf (fun d hd => sz d (vs d hd))
    af (fun d hd => sz d (as' d hd)) vu ad nl mj

set_option maxHeartbeats 3800000 in
set_predicate Gh72VaryingTree / gh72VaryingTree_m (w N X q T κ Q B p DP WP V W) in M using Z, Z.1 :=
  ⟪∀ b, b ∈ W ↔ b ∈ V ∧ ∀ k ∈ w, ∀ s v l, Fn0_d(k,w,s) → Fn0_d(k,DP,v) →
    Fn0_d(k,WP,l) → Td_zip_d(s,v,l) → l ⊆ b → Gh72Trial(w,N,X,q,T,κ,Q,B,p,s,k,v)⟫

set_option maxHeartbeats 3800000 in
include Z in
theorem gh_steel_varying_tree (w N X q T κ Q B p DP WP V : M.Domain) :
    ∃ W, Tree_d (M:=M) V W ∧ Gh72VaryingTree (M:=M) w N X q T κ Q B p DP WP V W := by
  obtainₛ W,rd := ⟪b ∈ V | ∀ k ∈ w, ∀ s v l, Fn0_d(k,w,s) → Fn0_d(k,DP,v) →
    Fn0_d(k,WP,l) → Td_zip_d(s,v,l) → l ⊆ b → Gh72Trial(w,N,X,q,T,κ,Q,B,p,s,k,v)⟫
  refine ⟨W,⟨fun b bw => ((rd b).mp bw).1,?_⟩,rd⟩
  intro b bw r rv rb
  exact (rd r).mpr ⟨rv,fun k kw s v l sf vf lf zip lr =>
    ((rd b).mp bw).2 k kw s v l sf vf lf zip (fun a ah => rb a (lr a ah))⟩

set_option maxHeartbeats 1800000 in
theorem gh_steel_varying_branch {b c : M.Domain} (hw : M.IsOmega w) (zf : Fn0_d w w z)
    (zip : Td_zip_d z b c)
    (pair : M.IsCartesianProduct J WP w DP) (fs : Fseq_space_d J w DP H)
    (fv : Fseq_space_d J w WP V)
    (fixed : Gh72Tree (M:=M) w N X q T κ Q B p z DP H S)
    (varied : Gh72VaryingTree (M:=M) w N X q T κ Q B p DP WP V W) :
    Branch_d V W c ↔ Branch_d H S b := by
  constructor
  · intro br r rh rb
    refine (fixed r).mpr ⟨rh,?_⟩
    intro k kw v vf vr
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K zf) kw
    let sf' := fn0_of_function_l K sf
    have sz := (ds_restrict_iff_l J sf (fn0_function_l K zf).1).mp sc
    obtain ⟨l,lf,pr⟩ := td_zip_exists_l Z pair sf' vf
    have lv := (fv l).mpr ⟨k,kw,fn0_function_l K lf⟩
    have lc := (Td_zip_d.subset_l Z sf' vf lf pr zip).mpr ⟨sz,fun a h => rb a (vr a h)⟩
    have t := ((varied l).mp (br l lv lc)).2 k kw s v l sf' vf lf pr (fun _ h => h)
    exact (trial_on_prefix Z hw kw sc sf' zf).mp t
  intro br r rv rc
  refine (varied r).mpr ⟨rv,?_⟩
  intro k kw s v l sf vf lf pr lr
  have sub := (Td_zip_d.subset_l Z sf vf lf pr zip).mp (fun a h => rc a (lr a h))
  have sc := (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K zf).1).mpr sub.1
  have vh := (fs v).mpr ⟨k,kw,fn0_function_l K vf⟩
  exact (trial_on_prefix Z hw kw sc sf zf).mpr (((fixed v).mp (br v vh sub.2)).2 k kw v vf (fun _ h => h))

set_option maxHeartbeats 3800000 in
include Z in
theorem gh_steel_varying_tree_od (hw : M.IsOmega w)
    (params : ∀ j : Fin 12, Od_d ([w,N,X,q,T,κ,Q,B,p,DP,WP,V].get j))
    (varied : Gh72VaryingTree (M:=M) w N X q T κ Q B p DP WP V W) : Od_d W := by
  let φ : UnarySchema 12 := ⟨closedₛ gh72VaryingTree_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) .newest⟩
  let ρ : Env M 12 := ⟨fun j => [w,N,X,q,T,κ,Q,B,p,DP,WP,V].get j,fun _ => w⟩
  apply gh_od_from_parameters Z hw φ ρ params
  intro Y
  have read : φ.denote ρ Y ↔ Gh72VaryingTree (M:=M) w N X q T κ Q B p DP WP V Y := by
    simp only [φ,schema_eval,gh72VaryingTree_sat_l Z]
    rfl
  exact read.trans ⟨fun yes => Z.1.eq_of_same_members Y W (fun b => (yes b).trans (varied b).symm),
    fun eq => eq.symm ▸ varied⟩

set_option maxHeartbeats 3600000 in
/-- A *single* native OD tree works at every test real for the entire
specified family of systems. It is sound for the unrestricted existential.
An initial passing system is not an input to the construction. -/
theorem gh_steel_varying_tree_for_matrix {R θ P I D X x f g : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (pt : M.mem P θ) (index : Fseq_space_d J w w I) (num : GhNumbered Z θ D)
    (ox : Od_d X) (fam : GhFamily (M:=M) w P I D X)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R)
    (ox' : Od_d x) (of' : Od_d f) (og : Od_d g) (φ : Rt_form_m 4) :
    ∃ p DP WP V W, M.mem p θ ∧ M.IsCartesianProduct J DP D p ∧
      M.IsCartesianProduct J WP w DP ∧ Fseq_space_d J w WP V ∧ Tree_d V W ∧ Od_d W ∧
      ∀ z, M.mem z R → (Tp_projection_d J w w WP V W z ↔
        ∃ F Y, M.mem F X ∧ GhAcceptedSet (M:=M) w R P F Y ∧ Rt_truth_d Y R φ (fun i => [z,x,f,g].get i)) := by
  have cover := gh_family_cover Z real ad th index num fam
  obtain ⟨q,T,E,tr,law⟩ := gh_four_tests Z real ad dc th pt index ox cover fam xr fr gr ox' of' og (.neg φ)
  obtain ⟨κ,kt,p,small,Q,B,pr,sp,flip,_⟩ := gh_flip_family Z real ad dc th tr.1.1 index
    (gh_numbered_cover Z real th tr.1.2.2.2.1)
  obtainₛ DP,pair := ⟪D × p⟫ using J
  obtain ⟨H,fs⟩ := ZF.fseq_space_exists_l J Z real.1 DP
  obtainₛ WP,square := ⟪w × DP⟫ using J
  obtain ⟨V,fv⟩ := ZF.fseq_space_exists_l J Z real.1 WP
  obtain ⟨N,on',enum⟩ := gh_schedule Z real.1
  obtain ⟨W,tree,vary⟩ := gh_steel_varying_tree Z w N X q T κ Q B p DP WP V
  have ow := od_ordinal_l Z (real.1.isOrdinal K)
  have cart {a b c : M.Domain} (pa : M.IsCartesianProduct J c a b) (oa : Od_d a) (ob : Od_d b) : Od_d c :=
    (ob_ordinal_parameter_l Z (real.1.isOrdinal K)).mp
      (ob_product_l Z w (ob_of_od_l Z w oa) (ob_of_od_l Z w ob) pa)
  have oq := od_ordinal_l Z (th.1.mem tr.1.1)
  have op := od_ordinal_l Z (th.1.mem small)
  have odp := cart pair num.1 op
  have owp := cart square ow odp
  have oQ := cart pr ow oq
  have oW := gh_steel_varying_tree_od Z real.1 (W:=W) (by
    intro j; exact Fin.cases ow (Fin.cases on' (Fin.cases ox (Fin.cases oq (Fin.cases tr.1.2.1
      (Fin.cases (od_ordinal_l Z (th.1.mem kt)) (Fin.cases oQ (Fin.cases (gh_words_od Z real.1 oQ sp)
      (Fin.cases op (Fin.cases odp (Fin.cases owp (Fin.cases (gh_words_od Z real.1 owp fv)
      (fun a => a.elim0)))))))))))) j) vary
  refine ⟨p,DP,WP,V,W,small,pair,square,fv,tree,oW,fun z zr => ?_⟩
  have zf := fn0_of_function_l K ((real.2 z).mp zr)
  obtain ⟨S,_,fixed⟩ := gh_steel_finite_attempt_tree Z w N X q T κ Q B p z DP H
  have eq {F Y} (fx : M.mem F X) (rd : GhAcceptedSet (M:=M) w R P F Y) :
      (∃ h, GhCandidate (M:=M) w X q T κ Q B p z F h) ↔ Rt_truth_d Y R φ (fun i => [z,x,f,g].get i) := by
    obtain ⟨A,fa⟩ := gh_operation_value Z tr fx
    obtain ⟨af,pres⟩ := tr.1.2.2.2.2.2 F A fa
    obtain ⟨L,out⟩ := flip A (fun _ _ su => (af.bound_l su).2) pres
    exact (gh_candidate_run Z real.1 zf out fa tr).trans ((not_congr (law F fx Y rd z zr)).trans Classical.not_not)
  constructor
  · intro proj
    obtain ⟨b,c,bf,_,zip,hit⟩ := (tp_zip_branch_l Z square zf).mp proj
    have br := (gh_steel_varying_branch Z real.1 zf zip square fs fv fixed vary).mp hit
    obtain ⟨F,h,good,_,_⟩ := gh_steel_finite_attempt_decode Z real.1 index enum pair fs fam tr fixed zf bf br
    obtain ⟨get,rd⟩ := gh_accepted_sets Z w R P
    exact ⟨F,get F,good.1,rd F,(eq good.1 (rd F)).mp ⟨h,good⟩⟩
  rintro ⟨F,Y,fx,rd,yes⟩
  obtain ⟨h,good⟩ := (eq fx rd).mpr yes
  obtain ⟨b,bf,br⟩ := gh_steel_finite_attempt_encode Z real.1 index enum pair fam fixed good
  obtain ⟨c,cf,zip⟩ := td_zip_exists_l Z square zf bf
  exact (tp_zip_branch_l Z square zf).mpr ⟨b,c,bf,cf,zip,
    (gh_steel_varying_branch Z real.1 zf zip square fs fv fixed vary).mpr br⟩

#print axioms gh_steel_varying_tree_for_matrix

#print axioms gh_steel_varying_tree
#print axioms gh_steel_varying_branch
#print axioms gh_steel_varying_tree_od
end UltimateL.Intro.RankMarker
