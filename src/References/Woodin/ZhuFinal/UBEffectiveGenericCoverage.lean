import UBEffectiveConeBranch
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

include Z ZE in
/-- An actual generic for the common analytic forcing computes every old
real by the same fixed effective Rud frame. This is stronger than merely
constructible capture and supplies the effective shared omega enumeration. -/
theorem eff_analytic_generic_coverage (e:FullMap M E) (AE:E.Models ZFC)
    {w R z H h F idx L A N D b C U P O Q V k:M.Domain}{G:E.Domain}
    (real:Baire_d J w R)(hw':E.IsOmega (e.map w))(ze:∀a,¬M.mem a z)
    (ords:∀a,E.IsOrdinal a→∃b,M.IsOrdinal b∧e.map b=a)
    (base:EffGameBase Z w H F idx L A)(nh:M.mem N H)(np:Npair_d J w N)
    (hf:M.IsSetFunctionFromTo J h w H)(ho:M.IsSetSurjectiveOnto J h w H)
    (low:∀u S,M.mem u R→Seed (M:=M) z u S→
      La_d S H∧La_d S h∧La_d S F∧La_d S idx∧La_d S L∧La_d S A∧La_d S N)
    (B:ZhuDegreeData Z R D b C)(ul:Maximal_d (ℳ:=M) D U)(cc:Cc_d w D U)
    (cone:ZhuConeMeasure (M:=M) D C U)
    (br:∀x d,Rd_entry_d x d b↔M.mem x R∧VpRudDegree w R H x d)
    (cr:∀d f,Rd_entry_d d f C↔M.mem d D∧M.mem f D∧M.MemberSubset d f)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q O↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (qr:∀T,M.mem T Q↔EffAnalyticOnly Z w R H F N T)
    (kf:M.IsSetFunctionFromTo J k Q P)
    (body:∀T p,Rd_entry_d T p k→EffAnalyticBody Z R F N T p)
    (refl:∀T T' p q,Rd_entry_d T p k→Rd_entry_d T' q k→
      (Rd_entry_d T T' V↔M.MemberSubset p q))
    (dense:∀p,M.mem p P→∃T q,M.mem T Q∧Rd_entry_d T q k∧M.MemberSubset q p)
    (gsub:E.MemberSubset G (e.map Q))
    (gen:Generic_d M Q V Q (fun q=>E.mem (e.map q) G)):
    ∃G0 r,E.MemberSubset G0 (e.map P)∧
      (∀p,E.mem (e.map p) G0↔M.mem p P∧∃T q,E.mem (e.map T) G∧Rd_entry_d T q k∧M.MemberSubset q p)∧
      Generic_d M P O P (fun p=>E.mem (e.map p) G0)∧
      E.IsSetFunctionFromTo JE r (e.map w) (e.map w)∧
      (∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧
        ∃p,E.mem (e.map p) G0∧∀x,M.mem x p→Rd_entry_d n v x)∧
      ∀c,M.mem c R→VpRudLe (e.map w) (e.map H) (e.map c) r:=by
  obtain ⟨G0,sub,readG,generic⟩:=eff_actual_generic_image Z ZE e order kf refl dense gsub gen
  obtain ⟨r,rf,read⟩:=eff_positive_generic_real Z ZE e real B ul cc cone pc order sub generic
  refine ⟨G0,r,sub,readG,generic,rf,read,?_⟩
  intro c cR
  obtain ⟨d,dd,cd⟩:=B.map.2.2 c cR
  obtain ⟨p,pg,cp⟩:=zhu_generic_hits_cone Z B dd pc order generic
  obtain ⟨_,T,q,Tg,Tq,qp⟩:=(readG p).mp pg
  have qg:E.mem (e.map q) G0:=(readG q).mpr ⟨kf.output_mem_of_pairMember Tq,T,q,Tg,Tq,fun _ h=>h⟩
  obtain ⟨x,t,xf,tf,rp,branch⟩:=eff_generic_analytic_branch Z ZE e real hw' (ZFC.dc_l JE AE hw')
    base.space base.num np B ul cc cone pc order generic rf read (body T q Tq) qg
  have all a (ar:M.mem a R)(hit:EffAnalyticAt Z R F N T a):VpRudLe w H c a:=by
    have aq: M.mem a q:=(body T q Tq a).mpr ⟨ar,hit⟩
    obtain ⟨v,vd,av,dv⟩:=cp a (qp a aq)
    exact (eff_degree_subset Z real.1 cR ((br c d).mp cd).2 ((br a v).mp av).2).mp ((cr d v).mp dv).2.2
  exact eff_old_cone_branch Z ZE e AE real hw' ze ords base nh np hf ho low
    ((qr T).mp (kf.input_mem_of_pairMember Tq)).1 cR all rf xf tf rp branch

#print axioms eff_analytic_generic_coverage
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
