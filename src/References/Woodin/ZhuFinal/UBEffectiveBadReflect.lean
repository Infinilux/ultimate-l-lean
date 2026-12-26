import UBEffectiveBadRead
import UBEffectiveFrameLow
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

include Z in
theorem eff_finite_enclosure {w:M.Domain}(hw:M.IsOmega w){n:Nat}(v:Fin n→M.Domain)
    (hc:∀i,HCActual w (v i)):
    ∃T,M.TransitiveSet T∧M.CardinalLessOrEqual J T w∧∀i,M.mem (v i) T:=by
  induction n with
  | zero=>exact ⟨w,hw.transitive K,ZF.exists_inclusionInjection Z J (fun _ h=>h),fun i=>i.elim0⟩
  | succ n ih=>
    obtain ⟨A,at',ac,all⟩:=ih (fun i=>v i.succ) (fun i=>hc i.succ)
    obtain ⟨B,h,bt,b0,hf,hi⟩:=hc 0
    have bc:M.CardinalLessOrEqual J B w:=⟨h,fn0_function_l K hf,fun a b i ai bi=>
      hi a (hf.bound_l ai).1 b (hf.bound_l bi).1 i (hf.bound_l ai).2 ai bi⟩
    obtain ⟨T,tr⟩:=KP.exists_unionOfTwo K A B
    exact ⟨T,fun a aa x xa=>(tr x).mpr (((tr a).mp aa).elim
      (fun ab=>.inl (at' a ab x xa)) (fun ab=>.inr (bt a ab x xa))),
      ZF.countable_union_two_l J Z hw ac bc tr,
      Fin.cases ((tr _).mpr (.inr b0)) (fun i=>(tr _).mpr (.inl (all i)))⟩

include Z in
theorem eff_bad_marker {w H F N L T c:M.Domain}(hw:M.IsOmega w)
    (tr:M.TransitiveSet H)(rud:Rd_closed_d H)(hc:M.CardinalLessOrEqual J H w)
    (wh:M.mem w H)(fh:M.mem F H)(nh:M.mem N H)
    (prod:M.IsCartesianProduct J L w w)(tree:Tree_d F T)(cf:Fn0_d w w c):
    ∃A,M.TransitiveSet A∧M.CardinalLessOrEqual J A w∧M.mem w A∧
      ∀i:Fin 7,M.mem ([c,T,L,N,F,H,w].get i) A:=by
  have hh:=gh_counted_subset Z hw tr hc (fun _ h=>h)
  have ch:HCActual w c:=gh_counted_subset Z hw tr hc
    (eff_function_subset Z rud (tr w wh) (tr w wh) (fn0_function_l K cf))
  have th:HCActual w T:=gh_counted_subset Z hw tr hc (fun a at'=>tr F fh a (tree.1 a at'))
  have lh:HCActual w L:=gh_counted_subset Z hw tr hc (fun p pp=>by
    obtain ⟨a,aw,b,bw,pair⟩:=(prod p).mp pp
    exact rud .opair a b a (tr w wh a aw) (tr w wh b bw) (tr w wh a aw) p (rd_opair_value_l Z.1 pair))
  obtain ⟨A,at',ac,all⟩:=eff_finite_enclosure Z hw (fun i:Fin 7=>[c,T,L,N,F,H,w].get i)
    (Fin.cases ch (Fin.cases th (Fin.cases lh (Fin.cases (hc_member hh nh)
      (Fin.cases (hc_member hh fh) (Fin.cases hh (Fin.cases (hc_member hh wh) fun i=>i.elim0)))))))
  exact ⟨A,at',ac,all 6,all⟩

include Z in
theorem eff_bad_witness {w H F N L T c y x t M0:M.Domain}(AC:M.Models ZFC)
    (hw:M.IsOmega w)(tr:M.TransitiveSet H)(rud:Rd_closed_d H)(hc:M.CardinalLessOrEqual J H w)
    (wh:M.mem w H)(prod:M.IsCartesianProduct J L w w)(np:Npair_d J w N)
    (pair:Kq_pair_word_d w L N w y x t)(branch:Branch_d F T t)
    (bad:¬VpRudLe w H c y)
    (mt:M.TransitiveSet M0)(mc:M.CardinalLessOrEqual J M0 w):
    ∃B V,M.TransitiveSet B∧M.CardinalLessOrEqual J B w∧M.MemberSubset M0 B∧
      M.mem V B∧EffBadSpec w H F N L T c V:=by
  obtain ⟨yf,xf,tf,_⟩:=(kq_pair_word_iff_l Z prod np).mp pair
  obtain ⟨η,δ,V,U,le,ld,we,ed,ec,dc,vr,ur,hv,vu⟩:=eff_fixed_counted_cuts Z hw tr hc
  obtain ⟨S,C,A,G,T0,k,seed,yc,wa,wc,st,ct,_,tc,cert,_,_⟩:=
    eff_ranked_hull_witness Z AC hw tr hc le ld we vr ur hv vu yf (vp_rud_le_refl Z hw (T:=H) (x:=y))
  have lev:Rd_iter_d S w C:=⟨T0,A,G,cert,wa,wc⟩
  have nc:¬M.mem c C:=fun cy=>bad ⟨S,C,seed,lev,cy⟩
  obtain ⟨p,ps,ex⟩:=eff_seed_exact_complete Z tr
    (eff_function_subset Z rud (tr w wh) (tr w wh) (fn0_function_l K yf)) seed
  have hT:=gh_counted_subset Z hw cert.trans tc (fun _ h=>h)
  have hy:=actual_real_hc_zf Z hw yf
  have hx:=actual_real_hc_zf Z hw xf
  have ht:=actual_real_hc_zf Z hw tf
  have hM:=gh_counted_subset Z hw mt mc (fun _ h=>h)
  obtain ⟨V0,vt,vc,all⟩:=eff_finite_enclosure Z hw (fun i:Fin 5=>[M0,T0,y,x,t].get i)
    (Fin.cases hM (Fin.cases hT (Fin.cases hy (Fin.cases hx (Fin.cases ht fun i=>i.elim0)))))
  obtain ⟨B,br⟩:=KP.exists_insert K V0 V0
  have bt:M.TransitiveSet B:=fun a ab z za=>(br z).mpr (.inl (((br a).mp ab).elim (fun av=>vt a av z za) (fun eq=>eq ▸ za)))
  have bc:=ZF.countable_insert_l J Z hw vc br
  have sub:M.MemberSubset M0 B:=fun a am=>(br a).mpr (.inl (vt M0 (all 0) a am))
  let v:Fin 9→M.Domain:=fun i=>[T0,G,A,C,p,S,t,x,y].get i
  have inside:∀i,M.mem (v i) V0:=Fin.cases (all 1)
    (Fin.cases (vt T0 (all 1) G cert.graph)
    (Fin.cases (vt T0 (all 1) A cert.domain)
    (Fin.cases (vt T0 (all 1) C ct)
    (Fin.cases (vt S (vt T0 (all 1) S st) p ps)
    (Fin.cases (vt T0 (all 1) S st)
    (Fin.cases (all 4) (Fin.cases (all 3) (Fin.cases (all 2) fun i=>i.elim0))))))))
  exact ⟨B,V0,bt,bc,sub,(br V0).mpr (.inr rfl),v,inside,⟨pair,branch,ex,wa,wc,nc⟩,cert⟩

#print axioms eff_bad_marker
#print axioms eff_bad_witness
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
