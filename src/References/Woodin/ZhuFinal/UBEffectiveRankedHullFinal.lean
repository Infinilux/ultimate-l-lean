import UBEffectiveRankedCert
import ColumnRealHCZF
import CountedLimitRank
import YesMetaZFC.SetTheory.RankImage
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.RouteA UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P" => ZF.models_kpi_l Z
set_option maxHeartbeats 3500000

include Z in
/-- The rank altitude is genuinely counted in the SAME native model.
No externally chosen wellorder of its naturals is used. -/
theorem eff_fixed_counted_cuts {w H:M.Domain}(hw:M.IsOmega w)(tr:M.TransitiveSet H)
    (hc:M.CardinalLessOrEqual J H w):
    ∃ η δ V U,M.IsLimitOrdinal η∧M.IsLimitOrdinal δ∧M.mem w η∧M.mem η δ∧
      M.CardinalLessOrEqual J η w∧M.CardinalLessOrEqual J δ w∧V_d J η V∧V_d J δ U∧M.mem H V∧M.mem V U:=by
  obtain ⟨α,k,oa,kf,ko,kr⟩:=ZF.rk_image_l J Z tr
  have ac:=ZF.ordinal_image_bound_l J Z (hw.isOrdinal K) hc kf ko
  obtain ⟨η,le,ae,we,ec⟩:=counted_limit_rank_above Z hw oa ac
  obtain ⟨δ,ld,ed,_wd,dc⟩:=counted_limit_rank_above Z hw le.1 ec
  obtain ⟨A,ar⟩:=ZF.v_exists_l J Z oa
  obtain ⟨V,vr⟩:=ZF.v_exists_l J Z le.1
  obtain ⟨U,ur⟩:=ZF.v_exists_l J Z ld.1
  have hv:M.mem H V:=by
    apply (ZF.v_unfold_l J Z vr H).mpr
    refine ⟨α,A,ae,ar,fun x xh=>?_⟩
    obtain ⟨β,ba,xb⟩:=kf.2.2 x xh
    exact (ZF.rk_mem_l J Z ((kr x β).mp xb).2 ar).mpr ba
  exact ⟨η,δ,V,U,le,ld,we,ed,ec,dc,vr,ur,hv,ZF.v_mem_l J Z vr ur ed⟩

include Z in
/-- Use only the given counted native upper rank for ALL candidate true
finite-Rud witnesses. An actual rank function into δ names every edge. -/
theorem eff_ranked_hull_witness (AC:M.Models ZFC) {w H η δ V U x y:M.Domain}
    (hw:M.IsOmega w)(tr:M.TransitiveSet H)(hc:M.CardinalLessOrEqual J H w)
    (le:M.IsLimitOrdinal η)(ld:M.IsLimitOrdinal δ)(we:M.mem w η)(vr:V_d J η V)(ur:V_d J δ U)
    (hv:M.mem H V)(vu:M.mem V U)(yf:Fn0_d w w y)(xy:VpRudLe w H x y):
    ∃ S C A F T k,Seed (M:=M) H y S∧M.mem x C∧M.mem w A∧Rd_entry_d w C F∧
      M.mem S T∧M.mem C T∧M.MemberSubset T U∧M.CardinalLessOrEqual J T w∧
      Rc_cert_d rd_iter_op_s (rd_seed_env_l S) A F T∧M.IsSetFunctionFromTo J k T δ∧
      (∀a b i j,M.mem a T→M.mem b T→M.mem a b→Rd_entry_d a i k→Rd_entry_d b j k→M.mem i j):=by
  obtain ⟨S,C,sd,cl,xc⟩:=(vp_rud_le_closure Z hw).mp xy
  have hcH:HCActual w H:=gh_counted_subset Z hw tr hc (fun _ a=>a)
  have hcy:=actual_real_hc_zf Z hw yf
  have sc:M.CardinalLessOrEqual J S w:=by
    obtain ⟨p,pp,tc⟩:=sd
    obtain ⟨W,h,tW,pW,fn,inj⟩:=hc_unordered_pair AC hw hcH hcy pp
    have j:M.IsSetInjectionFromTo J h W w:=⟨fn0_function_l K fn,fun a b i ai bi=>inj a
      (fn.bound_l ai).1 b (fn.bound_l bi).1 i (fn.bound_l ai).2 ai bi⟩
    obtain ⟨i,ii⟩:=ZF.exists_inclusionInjection Z J (tc.2.2 W tW pW)
    exact ZF.exists_compositionInjection Z J ii j
  have cc:=vp_rud_hull_counted Z AC hw sd sc cl
  have tc:=rd_closure_transitive_l P sd.transitive cl
  have wv:=ZF.v_ordinal_mem_l J Z vr we
  have yv:=v_relation_mem_l J vr le wv (fun p py=>by
    obtain ⟨a,aw,b,bw,ab⟩:=yf.1 p py
    exact ⟨a,aw,b,bw,ab⟩)
  have csub:=eff_hull_inside Z le vr hv yv sd cl
  have cv:=v_subset_mem_l J ur vu csub
  obtain ⟨A,oa,succ⟩:=KP.ordinal_successor_l K (hw.isOrdinal K)
  have ca:=ZF.countable_insert_l J Z hw (ZF.exists_inclusionInjection Z J (fun _ h=>h))
    (fun a=>(succ a).trans (or_congr Iff.rfl ⟨fun e=>Z.1.eq_of_same_members a w e,fun e=>e▸(fun _=>Iff.rfl)⟩))
  have awV:M.MemberSubset A V:=fun a aa=>((succ a).mp aa).elim (v_transitive_l J vr w wv a) (fun e=>(Z.1.eq_of_same_members a w e).symm▸wv)
  have av:=v_subset_mem_l J ur vu awV
  have leve:Rd_iter_d S w C:=by
    obtain ⟨w',ow',lev⟩:=cl
    obtain rfl: w'=w:=(omega0_iff_l P hw).mp ow'
    exact lev
  have readSucc a:M.mem a A↔M.mem a w∨a=w:=(succ a).trans (or_congr Iff.rfl
    ⟨fun e=>Z.1.eq_of_same_members a w e,fun e=>e▸(fun _=>Iff.rfl)⟩)
  obtain ⟨B,F,bp,ff,fh,fv,fr⟩:=eff_counted_iter_graph Z AC hw oa readSucc ca tc cc leve ld ur av cv
  obtain ⟨T,tu,tct,st,ct,cert⟩:=eff_counted_rank_certificate Z AC hw oa ca tc cc
    (rd_closure_spec_l P cl).2.1 bp ff fh fr ld ur av fv cv
  obtain ⟨α,k,_,kf,_,kr⟩:=ZF.rk_image_l J Z cert.trans
  have kbound a b (ab:Rd_entry_d a b k):M.mem b δ:=by
    obtain ⟨aT,rk⟩:=(kr a b).mp ab
    exact (ZF.rk_mem_l J Z rk ur).mp (tu a aT)
  have kf':M.IsSetFunctionFromTo J k T δ:=fn0_function_l K ((fn0_of_function_l K kf).retarget_l kbound)
  have wa: M.mem w A:=(readSucc w).mpr (.inr rfl)
  refine ⟨S,C,A,F,T,k,sd,xc,wa,(fr w C).mpr ⟨wa,leve⟩,st,ct,tu,tct,cert,kf',?_⟩
  intro a b i j _ _ ab ai bj
  exact ZF.rk_member_l J Z ((kr a i).mp ai).2 ((kr b j).mp bj).2 ab

#print axioms eff_fixed_counted_cuts
#print axioms eff_ranked_hull_witness
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
