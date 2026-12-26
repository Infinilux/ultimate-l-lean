import ColumnVpOutputGuard
import UltimateL_WoodinGHVoteChartedBoundary
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem vp_four_tags {w : M.Domain} (hw : M.IsOmega w) :
    ∃ u d e v,M.mem u w ∧ M.mem d w ∧ M.mem e w ∧ M.mem v w ∧
      (u≠d ∧ u≠e ∧ u≠v ∧ d≠e ∧ d≠v ∧ e≠v) := by
  obtain ⟨u,d,e,v,a,b,c,tw,nd,uw,dw,ne⟩ := vp_seven_tags Z hw
  refine ⟨u,d,e,v,uw,dw,tw e (.tail _ (.tail _ (.head _))),
    tw v (.tail _ (.tail _ (.tail _ (.head _)))),?_⟩
  simp_all [List.nodup_cons,not_or,eq_comm]

include Z in
theorem vp_zip_left_unique {w B q x y v r : M.Domain}
    (xf : M.IsSetFunctionFromTo J x w w) (yf : M.IsSetFunctionFromTo J y w w)
    (vf : M.IsSetFunctionFromTo J v w B) (z : Td_zip_d x v q) (z' : Td_zip_d y r q) :
    x=y := by
  apply xf.1.1.eq_of_pairMember_iff Z.1 yf.1.1
  intro i n
  constructor
  · intro in'
    obtain ⟨p,pB,ip⟩ := vf.2.2 i (xf.input_mem_of_pairMember in')
    obtain ⟨a,anp⟩ := J.total n p
    obtain ⟨n',p',in'',ip',an'p'⟩ := (z' i a).mp ((z i a).mpr ⟨n,p,in',ip,anp⟩)
    exact (kpair_injective_l M anp an'p').1 ▸ in''
  · intro in'
    obtain ⟨m,mw,im⟩ := xf.2.2 i (yf.input_mem_of_pairMember in')
    obtain ⟨p,pB,ip⟩ := vf.2.2 i (yf.input_mem_of_pairMember in')
    obtain ⟨a,amp⟩ := J.total m p
    obtain ⟨m',p',im',ip',am'p'⟩ := (z' i a).mp ((z i a).mpr ⟨m,p,im,ip,amp⟩)
    have eq := (kpair_injective_l M amp am'p').1.trans (yf.1.2 _ _ _ im' in')
    exact eq ▸ im

include Z in
theorem vp_guard_tree_projection {w R Q F C B L z E T σ Y X V : M.Domain}
    (real : Baire_d J w R) (fs : Fseq_space_d J w Q F)
    (pair : M.IsCartesianProduct J X w w) (prod : M.IsCartesianProduct J V Q X)
    (digits : ∀ p a,Rd_entry_d p a T → ∃ i,M.mem i w ∧ ∃ n,M.mem n w ∧ KPair_d M a i n)
    (win : OrdWinner Z true w Q F σ (VpPlayGood (M:=M) w R Y C B L z E T))
    (coverage : ∀ y,M.mem y Y → ∃ play P,Fn0_d w Q play ∧ Gm_follows_d J true w σ play ∧
      VpPlayRange (M:=M) w play P ∧ VpGameOutput (M:=M) C B L z E T P y) :
    GhOrdinaryProjection Z w V Y := by
  obtain ⟨tu,td,te,tv,uw,dw,ew,vw,distinct⟩ := vp_four_tags Z real.1
  obtain ⟨D,dp⟩ := ZF.exists_cartesianProduct Z J w V
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z real.1 D
  obtainₛ S,sr := ⟪s ∈ G | VpLocalGuard(w,C,B,L,z,E,T,tu,td,te,tv,s) ∧ VpStrategyGuard(w,F,σ,s)⟫
  refine ⟨D,G,S,dp,gs,⟨fun s h=>((sr s).mp h).1,?_⟩,?_⟩
  · intro s ss r rg sub
    have h := (sr s).mp ss
    exact (sr r).mpr ⟨rg,vp_local_guard_mono Z sub h.2.1,vp_strategy_guard_mono Z sub h.2.2⟩
  intro x xf
  constructor
  · intro hit
    obtain ⟨v,q,vf,qf,zip,br⟩ := (tp_zip_branch_l Z dp xf).mp hit
    obtain ⟨y,play,h,s,v',yf,pf,hf,sf,v'f,zip',mat⟩ := vp_unpack_tape Z pair prod dp qf
    have eq : x=y := vp_zip_left_unique Z (fn0_function_l K xf) (fn0_function_l K yf)
      (fn0_function_l K vf) zip zip'
    have guard := vp_guard_branch Z real.1 gs (fn0_function_l K qf) br (fun s st=>((sr s).mp st).2.1)
    have follow := vp_strategy_guard_branch Z real.1 gs fs (fn0_function_l K qf) br
      (fn0_function_l K pf) mat (fun s st=>((sr s).mp st).2.2)
    obtain ⟨P,pr,out⟩ := vp_output_of_guard Z real.1 (fn0_function_l K yf) (fn0_function_l K pf)
      (fn0_function_l K hf) (fn0_function_l K sf) mat guard digits uw dw ew vw
    have good := (vp_play_good_range Z pr).mp (win.2 play pf follow)
    exact eq.symm ▸ good y ((real.2 y).mpr (fn0_function_l K yf)) out
  · intro xy
    obtain ⟨play,P,pf,follow,pr,H,filt,dense,digit⟩ := coverage x xy
    obtain ⟨h,hf,enum⟩ := vp_filter_index_enumeration Z (fn0_function_l K pf) pr
      (fun p ph=>(filt.2.1 p ph).2.1) (by obtain ⟨p,ph,_⟩ := filt.1; exact ⟨p,ph⟩)
    obtain ⟨s,sf,select⟩ := vp_witness_selector Z real.1 (fn0_function_l K pf) hf
      (fn0_function_l K xf) pr enum filt dense digit distinct
    obtain ⟨q,qf,mat,v,vf,zip⟩ := vp_pack_tape Z pair prod dp xf pf (fn0_of_function_l K hf) (fn0_of_function_l K sf)
    have guard := vp_local_guard_of_output Z (fn0_function_l K xf) hf (fn0_function_l K pf) mat enum filt digit select uw dw ew vw
    have strat := vp_strategy_guard_of_follows Z fs (fn0_function_l K pf) mat follow
    have br : Branch_d G S q := fun r rg sub=>(sr r).mpr ⟨rg,vp_local_guard_mono Z sub guard,vp_strategy_guard_mono Z sub strat⟩
    exact (tp_zip_branch_l Z dp xf).mpr ⟨v,q,vf,qf,zip,br⟩
#print axioms vp_guard_tree_projection
end UltimateL.RouteCol
