import UBEffectiveGame
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

theorem eff_cone_dichotomy {w R T F E L H A:M.Domain}
    (real:Baire_d J w R)(ad:AD_d J)(base:EffGameBase Z w T F E L H)(sub:M.MemberSubset A R)
    (inv:∀x y,M.mem x R→M.mem y R→VpRudLe w T x y→VpRudLe w T y x→(M.mem x A↔M.mem y A)):
    ∃ c,M.mem c R∧((∀x,M.mem x R→VpRudLe w T c x→M.mem x A)∨
       (∀x,M.mem x R→VpRudLe w T c x→¬M.mem x A)):=by
  rcases (ad_iff_l J Z.1 real base.space).mp ad A sub with ⟨σ,sf,win⟩|⟨σ,sf,win⟩
  · obtain ⟨c,cr,dec⟩:=gs_encode_l J Z real base.num.function sf
    refine ⟨c,cr,.inl ?_⟩
    intro x xr above
    obtain ⟨r,rr,rx,fol,read⟩:=eff_play_split Z real base cr xr dec above true
    have xr':=eff_game_reindex Z base ((real.2 r).mp rr) ((real.2 x).mp xr) true read
    exact (inv x r xr rr xr' rx).mpr (win r rr fol)
  · obtain ⟨c,cr,dec⟩:=gs_encode_l J Z real base.num.function sf
    refine ⟨c,cr,.inr ?_⟩
    intro x xr above
    obtain ⟨r,rr,rx,fol,read⟩:=eff_play_split Z real base cr xr dec above false
    have xr':=eff_game_reindex Z base ((real.2 r).mp rr) ((real.2 x).mp xr) false read
    exact fun h=>win r rr fol ((inv x r xr rr xr' rx).mp h)

set_predicate EffNpRow / eff_np_row_m (w P N i a) in M satisfies eff_np_row_read :=
  ⟪∃j∈w,∃k∈w,kpair0_sat_l(a,j,k)∧∃p∈P,kpair0_sat_l(p,i,j)∧rd_entry0_sat_l(p,k,N)⟫
theorem eff_np_row_delta {n} (w P N i a:Term n):
    (eff_np_row_m w P N i a).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _
    (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))))

include Z in
theorem eff_np_index_mem {w T y S C N i:M.Domain}(ctx:EffRudContext w T y S C)
    (nh:M.mem N T)(np:Npair_d J w N)(iw:M.mem i w):
    ∃E,M.mem E C∧M.IsSetFunctionFromTo J E w w∧∀j k,Rd_entry_d j k E↔Np_d J N i j k:=by
  obtain ⟨P,ph,plaw⟩:=ctx.rudH.exists_l K .prod ctx.wh ctx.wh ctx.wh
  obtain ⟨E,ef,read⟩:=row_index_l J Z np iw
  refine ⟨E,?_,ef,read⟩
  let φ:Delta0UnarySchema 4:={
    code := closedₛ eff_np_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ eff_np_row_delta .. }
  let ρ:Env M 4:=⟨fun i' =>[w,P,N,i].get i',fun _=>i⟩
  apply ctx.sep Z φ ρ (Fin.cases (ctx.enclose_low Z ctx.wh) (Fin.cases (ctx.enclose_low Z ph)
    (Fin.cases (ctx.enclose_low Z nh) (Fin.cases (ctx.enclose_low Z (ctx.trH w ctx.wh i iw)) (fun i=>i.elim0)))))
    (ctx.enclose_low Z ph)
  intro a
  have eq : φ.toUnarySchema.denote ρ a↔EffNpRow w P N i a:=by
    simp only [schema_read,φ];rw [eff_np_row_read Z.1];rfl
  rw [eq]
  constructor
  · intro ae
    obtain ⟨j,jw,k,kw,ja⟩:=(fn0_of_function_l K ef).1 a ae
    obtain ⟨p,ip,pk⟩:=(read j k).mp ⟨a,ja,ae⟩
    exact ⟨(plaw a).mpr ⟨j,k,jw,kw,ja⟩,j,jw,k,kw,ja,p,(plaw p).mpr ⟨i,j,iw,jw,ip⟩,ip,pk⟩
  · rintro ⟨_,j,_,k,_,ja,p,_,ip,pk⟩
    obtain ⟨b,jb,be⟩:=(read j k).mpr ⟨p,ip,pk⟩
    exact (kpair_unique_l M Z.1 jb ja) ▸ be

include Z in
theorem eff_array_pack {w R T N F:M.Domain}(real:Baire_d J w R)
    (tr:M.TransitiveSet T)(rud:Rd_closed_d T)(wh:M.mem w T)(nh:M.mem N T)
    (np:Npair_d J w N)(ff:Fn0_d w R F):
    ∃y,M.mem y R∧∀i a,Rd_entry_d i a F→VpRudLe w T a y:=by
  have fn:=fn0_function_l K ff
  obtain ⟨y,yr,rows⟩:=array_encode_l J Z real np (D:=w) (fun _ h=>h) fn
  obtain ⟨S,C,ctx⟩:=eff_context_exists Z (y:=y) real.1 tr rud wh
  refine ⟨y,yr,fun i a ia=>?_⟩
  obtain ⟨E,ec,ef,rd⟩:=eff_np_index_mem Z ctx nh np (fn.input_mem_of_pairMember ia)
  have af:=(real.2 a).mp (fn.output_mem_of_pairMember ia)
  have law v u : Rd_entry_d v u a ↔ ∃j,Rd_entry_d v j E∧Rd_entry_d j u y:=
    ((rows i a ia).2 v u).trans (exists_congr fun j=>and_congr_left fun _=>(rd v j).symm)
  obtain ⟨P,ph,plaw⟩:=rud.exists_l K .prod wh wh wh
  have esub:=eff_function_subset Z rud (tr w wh) (tr w wh) ef
  let φ:Delta0UnarySchema 4:={
    code := closedₛ eff_compose_digit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ eff_compose_digit_delta .. }
  let ρ:Env M 4:=⟨fun i=>[w,w,E,y].get i,fun _=>w⟩
  apply ctx.le Z
  apply ctx.sep Z φ ρ (Fin.cases (ctx.enclose_low Z wh) (Fin.cases (ctx.enclose_low Z wh)
    (Fin.cases (ctx.enclose Z ec esub) (Fin.cases
      (ctx.enclose Z (ctx.ymem Z) (ctx.real_subset Z ((real.2 y).mp yr))) (fun i=>i.elim0))))) (ctx.enclose_low Z ph)
  intro p
  have read : φ.toUnarySchema.denote ρ p ↔ EffComposeDigit w w E y p := by
    simp only [schema_read,φ];rw [eff_compose_digit_read Z.1];rfl
  rw [read]
  constructor
  · intro pa
    obtain ⟨s,sw,v,vw,sp⟩:=(fn0_of_function_l K af).1 p pa
    obtain ⟨i,si,iv⟩:=(law s v).mp ⟨p,sp,pa⟩
    exact ⟨(plaw p).mpr ⟨s,v,sw,vw,sp⟩,s,sw,v,vw,sp,i,ef.output_mem_of_pairMember si,si,iv⟩
  · rintro ⟨_,s,_,v,_,sp,i,_,si,iv⟩
    obtain ⟨q,sq,qa⟩:=(law s v).mpr ⟨i,si,iv⟩
    exact (kpair_unique_l M Z.1 sq sp) ▸ qa

#print axioms eff_cone_dichotomy
#print axioms eff_np_index_mem
#print axioms eff_array_pack
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
