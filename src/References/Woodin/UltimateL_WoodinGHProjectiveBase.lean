import UltimateL_WoodinGHComputedHits
import UltimateL_WoodinGHInputTest
import UltimateL_WoodinGHFourTests
import UltimateL_WoodinGHPointclass
import UltimateL_WoodinGHGuardedFlip

/-! A homogeneous interpreter of projective formulas with an empty oracle.
There is no input-table premise: a definable principal presentation supplies
a constant operator on all of Baire space. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ z f g I : M.Domain}

include Z in
private theorem gh_ordinal_id_real (hw : M.IsOmega w) :
    ∃ b, Fn0_d w w b ∧ Od_d b := by
  obtain ⟨A,b,bf,od,law⟩ := gh_od_identity Z hw (od_ordinal_l Z (hw.isOrdinal K))
  have B := fn0_function_l K bf
  refine ⟨b,fn0_of_function_l K ⟨B.1,B.2.1,?_⟩,od⟩
  intro x xw
  exact ⟨x,xw,(law x x).mpr ⟨xw,rfl⟩⟩

private theorem gh_dummy_rows (hw : M.IsOmega w) (idx : Fseq_space_d J w w I) :
    ∃ F, Od_d F ∧ GhPresentation (M := M) w w I F := by
  obtain ⟨b,bf,ob⟩ := gh_ordinal_id_real Z hw
  obtain ⟨C,F,tab,val,read⟩ := gh_principal_actual_table Z hw bf idx
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have row {s n U} (fs : Fn0_d n w s) (su : Rd_entry_d s U F) :
      ∃ X r, Rq_words_d n w X ∧ Fn0_d n w r ∧ M.MemberSubset r b ∧ GhPrincipal X r U := by
    obtain ⟨_,m,_,X,r,sm,xs,rf,rb,u⟩ := (read s U).mp su
    obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K fs).2.1 (fn0_function_l K sm).2.1
    exact ⟨X,r,xs,rf,rb,u⟩
  refine ⟨F,gh_principal_table_od Z hw ow ob (gh_words_od Z hw ow idx) val,⟨C,tab⟩,?_,?_⟩
  · intro s n U _ sf su
    obtain ⟨X,r,xs,rf,_,up⟩ := row sf su
    obtain ⟨ul,cc⟩ := gh_principal_complete Z ((xs r).mpr rf) up
    obtain ⟨ν,_,nv⟩ := KP.ordinal_successor_l K (hw.isOrdinal K)
    exact ⟨X,xs,ul,gh_row_cc ((nv w).mpr (.inr fun _ => Iff.rfl)) ul (cc ν)⟩
  · intro x _ N atx n m U V nU mV nm
    obtain ⟨_,s,fs,_,su⟩ := (atx n U).mp nU
    obtain ⟨_,t,ft,_,tv⟩ := (atx m V).mp mV
    obtain ⟨X,r,xs,rf,rb,up⟩ := row fs su
    obtain ⟨Y,v,ys,vf,vb,vp⟩ := row ft tv
    have rb' := (ds_restrict_iff_l J (fn0_function_l K rf) (fn0_function_l K bf).1).mpr rb
    have vb' := (ds_restrict_iff_l J (fn0_function_l K vf) (fn0_function_l K bf).1).mpr vb
    obtain ⟨π,pf,lookup⟩ := rq_prefix_map_l Z nm ((rq_words_l Z).mp xs) ((rq_words_l Z).mp ys)
    have rv : M.MemberSubset r v := by
      intro q qr
      obtain ⟨i,im,a,_,k⟩ := rf.1 q qr
      obtain ⟨q',p,qq⟩ := (vb'.2 i a).mpr ⟨nm i im,((rb'.2 i a).mp ⟨q,k,qr⟩).2⟩
      exact kpair_unique_l M Z.1 p k ▸ qq
    have pr := (lookup v r).mpr ⟨(ys v).mpr vf,(xs r).mpr rf,rv⟩
    refine ⟨X,Y,xs,ys,?_⟩
    intro D sub
    obtainₛ E,law := ⟪y ∈ Y | ∃ a ∈ D, a ⊆ y⟫
    refine ⟨E,law,?_⟩
    constructor
    · intro d
      exact (vp E).mpr ⟨fun y hy => ((law y).mp hy).1,
        (law v).mpr ⟨(ys v).mpr vf,r,((up D).mp d).2,rv⟩⟩
    · intro e
      obtain ⟨_,a,ad,av⟩ := (law v).mp ((vp E).mp e).2
      have pa := (lookup v a).mpr ⟨(ys v).mpr vf,sub a ad,av⟩
      have eq := (fn0_function_l K pf).1.2 v a r pa pr
      exact (up D).mpr ⟨sub,eq ▸ ad⟩

set_option maxHeartbeats 1500000 in
private theorem gh_base_compute (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Fseq_space_d J w w I) :
    GhComputes Z w θ I R (fun _ _ => False) := by
  obtain ⟨b,ob,tab⟩ := gh_dummy_rows Z real.1 idx
  have oR := gh_baire_od Z real
  obtain ⟨_,G,GF,_,id⟩ := gh_od_identity Z real.1 oR
  have cover : GhPoolCover Z R R := ⟨G,(fn0_function_l K GF).1,fun x xr => ⟨x,xr,(id x x).mpr ⟨xr,rfl⟩⟩⟩
  obtain ⟨l,lt⟩ := th.2.1.1
  obtain ⟨ν,_,_,wv,vt,_⟩ := gh_reflecting_ranks Z real th lt w
  have wt := th.1.transitive ν vt w wv
  let φ : BinarySchema 1 := ⟨closedₛ ghEqual_m .newest (.bound 2)⟩
  let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  obtain ⟨A,T,tf,ot,look⟩ := gh_table Z φ real.1 ρ (fun _ y => y = b) (by
    intro x y; simp only [φ,schema_eval,ghEqual_sat_l Z.1]; rfl) oR (fun _ => ob)
    (fun _ _ => ⟨b,rfl⟩) (fun _ _ _ _ h k => h.trans k.symm)
  obtain ⟨E,tr⟩ := gh_transform Z real ad dc th idx wt tf ot cover
    (fun x y p => ((look x y).mp p).2.symm ▸ tab)
  have ready : GhComputes Z w θ I R (fun _ y => GhAccept (M := M) w w b y) :=
    ⟨w,T,E,⟨tr,gh_local_uniform (fun x a y c _ p q _ => by
      rw [((look x a).mp p).2,((look y c).mp q).2]; exact fun _ _ _ => Iff.rfl)⟩,
      fun x a p y _ => ((look x a).mp p).2 ▸ Iff.rfl⟩
  exact gh_false_test Z real ad dc th idx oR cover ready

set_option maxHeartbeats 1700000 in
theorem gh_projective_table (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) {e : M.Domain} (empty : ∀ a, ¬ M.mem a e)
    {k} (p : Rt_form_m k) (v : M.Domain → Fin k → M.Domain) (names : GhVariables (M := M) w v) :
    ∃ q I F Y, M.mem q θ ∧ Fseq_space_d J w w I ∧ Od_d F ∧
      GhPresentation (M:=M) w q I F ∧ GhAcceptedSet (M:=M) w R q F Y ∧
      ∀ x, Fn0_d w w x → (M.mem x Y ↔ Rt_truth_d e R p (v x)) := by
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  have oR := gh_baire_od Z real
  obtain ⟨_,G,GF,_,id⟩ := gh_od_identity Z real.1 oR
  have cover : GhPoolCover Z R R := ⟨G,(fn0_function_l K GF).1,fun x xr => ⟨x,xr,(id x x).mpr ⟨xr,rfl⟩⟩⟩
  obtain ⟨_,_,coord⟩ := gh_coordinates Z real
  obtain ⟨_,_,range,labels⟩ := gh_labels Z real
  have input : GhComputes Z w θ I R (fun _ x => M.mem x e) :=
    gh_compute_congr Z (gh_base_compute Z real ad dc th idx) (fun _ _ x _ => ⟨False.elim,empty x⟩)
  obtain ⟨q,T,E,tr,law⟩ := gh_template_tests Z real ad dc th idx oR cover coord range labels
    (Y := fun _ => e) input p v names
  obtain ⟨b,bf,ob⟩ := gh_ordinal_id_real Z real.1
  obtain ⟨A,ba⟩ := gh_operation_value Z tr ((real.2 b).mpr (fn0_function_l K bf))
  obtain ⟨Y,read⟩ := gh_accepted_sets Z w R q
  refine ⟨q,I,A,Y A,tr.1.1,idx,gh_transform_od Z real.1 tr ob ba,
    gh_operation_out Z tr ba,read A,?_⟩
  intro x xf
  exact (read A x).trans ((and_iff_right ((real.2 x).mpr (fn0_function_l K xf))).trans (law b A ba x xf))

theorem gh_projective_pointclass (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) {e : M.Domain} (empty : ∀ a, ¬ M.mem a e)
    {k} (p : Rt_form_m k) (v : M.Domain → Fin k → M.Domain) (names : GhVariables (M := M) w v) :
    GhPointclass Z w R θ (fun x => Rt_truth_d e R p (v x)) := by
  obtain ⟨q,I,F,Y,qt,idx,_,tab,read,yes⟩ := gh_projective_table Z real ad dc th empty p v names
  exact ⟨Y,⟨q,qt,I,F,idx,tab,read⟩,yes⟩

#print axioms gh_projective_pointclass
#print axioms gh_projective_table
end UltimateL.Intro.RankMarker
