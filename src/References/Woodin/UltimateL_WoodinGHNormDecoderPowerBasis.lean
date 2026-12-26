import UltimateL_WoodinGHReadyDecoderSupport
import UltimateL_WoodinGHSlidingLocalWitness
import UltimateL_WoodinGHNormSuccessorSeparation

/-! To pass a genuine fixed OD decoding tape to a larger carrier it
suffices to preserve the subsets of *one identified set*: the union
of the certificate's rank stages and the product omega times the
truth-table domain. No preservation of the powerset of the entire
source, of all formulas or of ordinal heights is postulated. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1200000

theorem gh_norm_native_rank_power_iff {T W a X B F : M.Domain} (tr : M.TransitiveSet T)
    (xt : M.mem X T) (bt : M.mem B T) (cert : ∀ u, M.mem u T → Vc_d a X B F u) :
    (∀ u, M.mem u W → Vc_d a X B F u) ↔
      ∀ u, M.mem u W → ∀ i, M.mem i a → ∀ Y, M.mem Y B → Rd_entry_d i Y F →
        M.MemberSubset u Y → M.mem u T := by
  constructor
  · intro all u uw i ia Y yb iy h
    exact tr X xt u ((all u uw).2.2.2.mpr ⟨i,ia,Y,yb,iy,h⟩)
  · intro closed u uw
    by_cases ut : M.mem u T
    · exact cert u ut
    have old := cert X xt
    have st {b Y : M.Domain} (sub : M.MemberSubset b a) (yt : M.MemberSubset Y T) :
        Vc_step_d b B F Y u := by
      exact iff_of_false (fun uy=>ut (yt u uy)) (fun ⟨j,jb,Y',yb,jy,h⟩=>
        ut (closed u uw j (sub j jb) Y' yb jy h))
    refine ⟨old.1,old.2.1,?_,st (fun _=>id) (tr X xt)⟩
    intro b ba Y yb edge
    exact st (old.1.transitive b ba) (tr Y (tr B bt Y yb))

theorem gh_norm_assign_space_up {T W w X E : M.Domain} (tr : M.TransitiveSet T) (tw : M.MemberSubset T W)
    (h : GhRelativeAssignments Z T w X E) :
    GhRelativeAssignments Z W w X E ↔ ∀ g, M.mem g W → M.IsSetFunctionFromTo J g w X → M.mem g T := by
  constructor
  · intro right g gw fn
    exact tr E h.1 g ((right.2 g gw).mpr fn)
  · intro closed
    refine ⟨tw E h.1,fun g gw=>?_⟩
    exact ⟨fun ge=>(h.2 g (tr E h.1 g ge)).mp ge,fun fn=>(h.2 g (closed g gw fn)).mpr fn⟩

private theorem pos_local_mem {T w X e a s x E : M.Domain} (hit : GhFixedLocal Z T w X e a s x E) :
    M.mem x X := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,yes,_⟩ := hit
  exact yes

private theorem step_up {T W f H c : M.Domain} (tw : M.MemberSubset T W)
    (h : GhStepTape Z T f H c) : GhStepTape Z W f H c := by
  rcases h with ⟨b,a,rd,p⟩|none
  · exact .inl ⟨b,a,rd,gh_pair_cert_up Z tw p⟩
  · exact .inr none

private theorem seq_up {T W w s p : M.Domain} (tw : M.MemberSubset T W)
    (h : GhSeqTape Z T w s p) : GhSeqTape Z W w s p := by
  obtain ⟨n,c,H,ht,nw,fc,hh,rows,last,hp⟩ := h
  refine ⟨n,c,H,tw H ht,nw,fc,hh,?_,step_up Z tw last,gh_pair_cert_up Z tw hp⟩
  intro i in' y iy
  obtain ⟨L,cut,hit⟩ := rows i in' y iy
  exact ⟨L,cut,step_up Z tw hit⟩

private theorem syntax_up {T W w a z : M.Domain} (tw : M.MemberSubset T W)
    (h : GhSyntaxTape Z T w a z) : GhSyntaxTape Z W w a z := by
  obtain ⟨n,F,k,G,c,nt,ft,gt,prog,graph,rows,seq,p⟩ := h
  refine ⟨n,F,k,G,c,tw n nt,tw F ft,tw G gt,prog,graph,?_,seq_up Z tw seq,gh_pair_cert_up Z tw p⟩
  intro i y iy
  obtain ⟨d,dd,k,p,i,j,t,c1,c2,p1,p2⟩ := rows i y iy
  exact ⟨d,dd,k,p,i,j,t,c1,c2,gh_pair_cert_up Z tw p1,gh_pair_cert_up Z tw p2⟩

theorem gh_norm_decoder_one_power {T C w q x : M.Domain} (tr : M.TransitiveSet T)
    (tc : M.MemberSubset T C) (rud : Rd_closed_d C) (tape : GhRootTape Z T w q x) :
    ∃ K, M.mem K C ∧ ∀ W, M.MemberSubset T W →
      (∀ u, M.mem u W → M.MemberSubset u K → M.mem u T) → GhRootTape Z W w q x := by
  obtain ⟨a,z,p,t,X,e,b,s,wt,xt,Xt,et,bt,st,p1,p2,⟨B,F,Bt,Ft,rank⟩,ee,ex,sc,seq,E,assign,pos,unique⟩ := tape
  obtain ⟨JH,jc,ub⟩ := rud.exists_l K .union (tc B Bt) (tc B Bt) (tc B Bt)
  obtain ⟨D,dc,pr⟩ := gh_club_product Z rud (tc w wt) (tc X Xt)
  obtain ⟨L,lc,join⟩ := rud.union_l K jc dc
  refine ⟨L,lc,fun W tw power=>?_⟩
  have rank' : Vr_d W a X := ⟨B,F,tw B Bt,tw F Ft,(gh_norm_native_rank_power_iff tr Xt Bt rank).mpr
    (fun u uw _ _ Y yb _ sub=>power u uw (fun v vu=>(join v).mpr (.inl ((ub v).mpr ⟨Y,yb,sub v vu⟩))))⟩
  have asg := (gh_norm_assign_space_up Z tr tw assign).mpr fun g gw fn=>power g gw <| by
    intro v vg
    obtain ⟨i,y,pair⟩ := fn.1.1 v vg
    have en : Rd_entry_d i y g := ⟨v,pair,vg⟩
    exact (join v).mpr (.inr ((pr v).mpr ⟨i,fn.input_mem_of_pairMember en,y,fn.output_mem_of_pairMember en,pair⟩))
  refine ⟨a,z,p,t,X,e,b,s,tw w wt,tw x xt,tw X Xt,tw e et,tw b bt,tw s st,gh_pair_cert_up Z tw p1,
    gh_pair_cert_up Z tw p2,rank',ee,ex,syntax_up Z tw sc,seq_up Z tw seq,E,asg,gh_fixed_local_mono Z tw pos,?_⟩
  exact fun y _ alt=>unique y (tr X Xt y (pos_local_mem Z alt)) (gh_fixed_local_enclosed Z tr pos alt)

#print axioms gh_norm_native_rank_power_iff
#print axioms gh_norm_assign_space_up
#print axioms gh_norm_decoder_one_power
end UltimateL.Intro.RankMarker
