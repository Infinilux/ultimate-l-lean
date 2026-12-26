import ColumnZhuMenuLocal
import ColumnVpGuardTree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 4000000

set_predicate VpMenuTapeLegal / vpMenuTapeLegal_m (δ s) in M :=
  ⟪∀i p,VpTapePlay(s,i,p) → p ∈ δ⟫

set_predicate VpMenuGuardTree / vpMenuGuardTree_m (w G δ C B L z E T tu td te tv H τ S) in M using Z,Z.1,J :=
  ⟪∀s,s ∈ S ↔ s ∈ G ∧ VpMenuTapeLegal(δ,s) ∧
    VpLocalGuard(w,C,B,L,z,E,T,tu,td,te,tv,s) ∧ VpStrategyGuard(w,H,τ,s)⟫

include Z in
theorem vp_menu_guard_tree {w R η δ X V D G C B L z E T tu td te tv H τ A Y : M.Domain}
    (real : Baire_d J w R) (pair : M.IsCartesianProduct J X w w)
    (prod : M.IsCartesianProduct J V η X) (dp : M.IsCartesianProduct J D w V)
    (gs : Fseq_space_d J w D G) (hs : Fseq_space_d J w δ H) (sub : M.MemberSubset δ η)
    (uw : M.mem tu w) (dw : M.mem td w) (ew : M.mem te w) (vw : M.mem tv w)
    (dist : tu≠td ∧ tu≠te ∧ tu≠tv ∧ td≠te ∧ td≠tv ∧ te≠tv)
    (digits : ∀ p a,Rd_entry_d p a T → ∃ i,M.mem i w ∧ ∃ n,M.mem n w ∧ KPair_d M a i n)
    (win : ∀ f,Fn0_d w δ f → Gm_follows_d J true w τ f →
      VpPlayGood w R Y C B L z E T f)
    (coverage : ∀ y,M.mem y A → ∃ play P,Fn0_d w δ play ∧ Gm_follows_d J true w τ play ∧
      VpPlayRange (M:=M) w play P ∧ VpGameOutput (M:=M) C B L z E T P y) :
    ∃ S,VpMenuGuardTree Z w G δ C B L z E T tu td te tv H τ S ∧ Tree_d G S ∧
      (∀ x,Fn0_d w w x → Tp_projection_d J w w D G S x → M.mem x Y) ∧
      ∀ x,M.mem x A → Fn0_d w w x → Tp_projection_d J w w D G S x := by
  obtainₛ S,sr := ⟪s ∈ G | VpMenuTapeLegal(δ,s) ∧ VpLocalGuard(w,C,B,L,z,E,T,tu,td,te,tv,s)
    ∧ VpStrategyGuard(w,H,τ,s)⟫
  refine ⟨S,sr,⟨fun s h=>((sr s).mp h).1,?_⟩,?_⟩
  · intro s ss r rg rs
    have h := (sr s).mp ss
    exact (sr r).mpr ⟨rg,fun i p ip=>h.2.1 i p (vp_support_mono (q:=r) (r:=s) (P:=fun u=>VpTapePlay (M:=M) u i p) (vp_support_play ip) rs),
      vp_local_guard_mono Z rs h.2.2.1,vp_strategy_guard_mono Z rs h.2.2.2⟩
  · refine ⟨?_,?_⟩
    · intro x xf hit
      obtain ⟨v,q,vf,qf,zip,br⟩ := (tp_zip_branch_l Z dp xf).mp hit
      obtain ⟨y,play,h,s,v',yf,pf,hf,sf,v'f,zip',mat⟩ := vp_unpack_tape Z pair prod dp qf
      have eq : x=y := vp_zip_left_unique Z (fn0_function_l K xf) (fn0_function_l K yf)
        (fn0_function_l K vf) zip zip'
      have pfun := fn0_function_l K pf
      have pd : M.IsSetFunctionFromTo J play w δ := ⟨pfun.1,pfun.2.1,fun i iw=>by
        obtain ⟨p,_,ip⟩ := pfun.2.2 i iw
        have supp := vp_support_play ((mat.playRead i p).mpr ip)
        obtain ⟨r,rs,hr⟩ := vp_support_branch Z real.1 gs (fn0_function_l K qf) br supp
        exact ⟨p,((sr r).mp rs).2.1 i p hr,ip⟩⟩
      have guard := vp_guard_branch Z real.1 gs (fn0_function_l K qf) br (fun s st=>((sr s).mp st).2.2.1)
      have follow := vp_strategy_guard_branch Z real.1 gs hs (fn0_function_l K qf) br pd mat
        (fun s st=>((sr s).mp st).2.2.2)
      obtain ⟨P,pr,out⟩ := vp_output_of_guard Z real.1 (fn0_function_l K yf) pd
        (fn0_function_l K hf) (fn0_function_l K sf) mat guard digits uw dw ew vw
      have good := (vp_play_good_range Z pr).mp (win play (fn0_of_function_l K pd) follow)
      exact eq.symm ▸ good y ((real.2 y).mpr (fn0_function_l K yf)) out
    · intro x xa xf
      obtain ⟨play,P,pf,follow,pr,Hf,filt,dense,digit⟩ := coverage x xa
      have pfun := fn0_function_l K pf
      obtain ⟨h,hf,enum⟩ := vp_filter_index_enumeration Z pfun pr
        (fun p ph=>(filt.2.1 p ph).2.1) (by obtain ⟨p,ph,_⟩ := filt.1; exact ⟨p,ph⟩)
      obtain ⟨s,sf,select⟩ := vp_witness_selector Z real.1 pfun hf
        (fn0_function_l K xf) pr enum filt dense digit dist
      obtain ⟨q,qf,mat,v,vf,zip⟩ := vp_pack_tape Z pair prod dp xf
        (fn0_of_function_l K (vp_menu_widen Z pfun sub)) (fn0_of_function_l K hf) (fn0_of_function_l K sf)
      have guard := vp_local_guard_of_output Z (fn0_function_l K xf) hf pfun mat enum filt digit select uw dw ew vw
      have strat := vp_strategy_guard_of_follows Z hs pfun mat follow
      have br : Branch_d G S q := fun r rg rs=>(sr r).mpr ⟨rg,
        fun i p ip=>pfun.output_mem_of_pairMember ((mat.playRead i p).mp (vp_support_mono (q:=r) (r:=q) (P:=fun u=>VpTapePlay (M:=M) u i p) (vp_support_play ip) rs)),
        vp_local_guard_mono Z rs guard,vp_strategy_guard_mono Z rs strat⟩
      exact (tp_zip_branch_l Z dp xf).mpr ⟨v,q,vf,qf,zip,br⟩

#print axioms vp_menu_guard_tree
end UltimateL.RouteCol

