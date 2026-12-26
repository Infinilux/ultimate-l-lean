import UBDerivedPureDisagreement
import AvgGenericDegreeCover
import UBDerivedDegreeCounted
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.RouteCol.AvgTree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 8000000

include Z in
/-- Pure sign stabilization for the one actual fixed pair. The old
all-stem disagreement function is packed down in the real
preserving Prikry quotient, and a single old counted degree sees
every such disagreement. Reading the whole trace on that degree
forces all accepted later stems to have the same ordinary signed
projection. The conclusion concerns this one payoff, not a model
reconstruction or any global hypothesis on all Hom*. -/
theorem vp_pure_sign_stabilization {w R S D U F P L b p0 τT τS τB W Y lam Γ t0 C0 x0:M.Domain}
    (count:∃d:Nat→M.Domain,Function.Surjective d)
    (real:Baire_d I w R)(ad:AD_d I)(dc:Dc_d I w)(space:Fseq_space_d I w D F)(words:Fseq_space_d I w Y W)
    (ordS:∀a,M.mem a S→M.IsOrdinal a)(degrees:RelDegreeSpace R S D)(martin:RelMartin R S D U)
    (ol:M.IsOrdinal lam)(gp:M.IsCartesianProduct I Γ lam lam)(yp:M.IsCartesianProduct I Y w Γ)
    (ult:Maximal_d (ℳ:=M) D U)(cc:FilterZF.Cc_d w D U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (p0pair:KPair_d M p0 t0 C0)(p0tree:MathiasTree Z w F D U t0 C0)
    (nt:Name_d M P τT)(ns:Name_d M P τS)(nb:Name_d M P τB)
    (pc:∀p,M.mem p P↔MathiasCondition Z w F D U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (law:VpPairNamesLaw Z P L p0 w R Y W τT τS τB O)(xR:M.mem x0 R)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)(bg:G b)(p0g:G p0)
    (e:FullMap M (extension_l M Z P L P G))(ground:∀a,Gval_d M P L P G a (e.map a))
    {B g:(extension_l M Z P L P G).Domain}(bv:Qval_d M P L P G τB B)
    (gf:(extension_l M Z P L P G).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gen))) g (e.map w) (e.map D))
    (fits:∀p t C,KPair_d M p t C→MathiasTree Z w F D U t C→
      (G p↔TreeFits (M:=extension_l M Z P L P G) (e.map F) g (e.map t) (e.map C))):
    ∃B₀ Ω Q FW T S',e.map B₀=B∧M.MemberSubset B₀ R∧M.IsOrdinal Ω∧GroundPair Z w R B₀ Ω Q FW T S':=by
  let ZE:=preserves_zf_l O Z gen
  have real':=no_new_baire_of_bits Z ZE e real (no_new_subsets_ground_map Z real.1 dc space ult cc O gen pc order bg e
    (fun a t ck=>vp_checked_value Z O gen bg e ground ck))
  obtain ⟨Ω,Q,FW,V,UT,US,Good,oΩ,qp,fs,utf,usf,tt,ss,gF,gr,pos,neg⟩:=
    vp_pure_sign_actual_rows Z count real dc space words ol gp yp ult cc O bp top p0pair p0tree nt ns nb pc order law xR
  obtain ⟨C,cp⟩:=ZF.exists_cartesianProduct Z I F F
  obtain ⟨Vdis,vf,disagree⟩:=vp_actual_pure_disagreement Z real oΩ qp fs cp utf usf gF tt ss pos neg xR
  obtain ⟨d,k,dd,kw,kd,captured⟩:=avg_generic_disagreement_cover Z ZE e real real' degrees martin ult space gen bg pc order gf fits cp vf
  obtain ⟨h,hf,onto⟩:=vp_degree_counted Z S real ad dc ordS ((degrees d).mp dd)
  obtain ⟨j,ji,_⟩:=ZF.exists_rightInverseInjection_of_surjection_from_ordinal Z I (real.1.isOrdinal K) hf onto
  obtain ⟨A,p,aD,pg,pp,old,table⟩:=vp_counted_trace_condition Z real.1 dc space ult cc O bp top pc order gen bg p0g e ground bv ⟨j,ji⟩
  obtain ⟨t,Ct,pt,ct⟩:=(pc p).mp pp.1
  obtain ⟨_,_,t',Ct',t0',C0',pt',p0t',ts,sc⟩:=(order p p0).mp pp.2.2
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M pt pt'
  obtain ⟨rfl,rfl⟩:=kpair_injective_l M p0pair p0t'
  have tg:=(gr t).mpr ⟨sc t ct.2.1,ts⟩
  have pureTable:=vp_trace_pure_agreement Z count real.1 space ult O bp top nb pc order pt ct table
  obtain ⟨T,tV,tT⟩:=utf.2.2 t ct.1
  obtain ⟨S',sV,tS⟩:=usf.2.2 t ct.1
  obtainₛ B₀,br:=⟪x∈R | VpPureSign(w,F,D,U,P,L,b,τB,t,x)⟫ using I
  have bsub:M.MemberSubset B₀ R:=fun x xb=>((br x).mp xb).1
  have actualSub:(extension_l M Z P L P G).MemberSubset B (e.map R):=by
    obtain ⟨T',tv⟩:=name_value_l (R:=L) (z:=P) (U:=G) nt
    obtain ⟨S',sv⟩:=name_value_l (R:=L) (z:=P) (U:=G) ns
    exact (law G gen p0g e ground T' S' B tv sv bv).2.2.1
  have exactBit x (xr:M.mem x R):VpPureSign Z w F D U P L b τB t x↔(extension_l M Z P L P G).mem (e.map x) B:=by
    obtain ⟨single,sing⟩:=KP.exists_singleton K x
    obtain ⟨zero,ze,zw⟩:=real.1.1.1
    obtain ⟨f,ff,fr⟩:=ZF.exists_constantFunction Z I (source:=single) zw
    have small:M.CardinalLessOrEqual I single w:=⟨f,ff,fun u v i ui vi=>
      ((sing u).mp (ff.input_mem_of_pairMember ui)).trans ((sing v).mp (ff.input_mem_of_pairMember vi)).symm⟩
    obtain ⟨A',q,aD,qg,qp,truth,table'⟩:=vp_counted_trace_condition Z real.1 dc space ult cc O bp top pc order gen bg pg e ground bv small
    obtain ⟨u,Cu,qu,cu⟩:=(pc q).mp qp.1
    obtain ⟨_,_,u',Cu',t',Ct',qu',pt',tu,uc⟩:=(order q p).mp qp.2.2
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M qu qu'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M pt pt'
    have uC:=uc u cu.2.1
    have ug:=(gr u).mpr ⟨sc u uC,fun v vt=>tu v (ts v vt)⟩
    have pureU:=vp_trace_pure_agreement Z count real.1 space ult O bp top nb pc order qu cu table'
    have own:VpPureSign Z w F D U P L b τB u x↔(extension_l M Z P L P G).mem (e.map x) B:=
      (pureU u cu.2.1 (fun _ h=>h) x ((sing x).mpr rfl)).trans (truth x ((sing x).mpr rfl)).symm
    have agrees:VpPureSign Z w F D U P L b τB t x↔VpPureSign Z w F D U P L b τB u x:=by
      apply Classical.byContradiction
      intro no
      have diff:VpSignDisagreement Z w F D U P L b τB t u x:=by
        by_cases ht:VpPureSign Z w F D U P L b τB t x
        · by_cases hu:VpPureSign Z w F D U P L b τB u x
          · exact (no (iff_of_true ht hu)).elim
          · exact .inl ⟨ht,hu⟩
        · by_cases hu:VpPureSign Z w F D U P L b τB u x
          · exact .inr ⟨ht,hu⟩
          · exact (no (iff_of_false ht hu)).elim
      obtain ⟨i,ip⟩:=I.total t u
      obtain ⟨y,yR,iy⟩:=vf.2.2 i ((cp i).mpr ⟨t,ct.1,u,cu.1,ip⟩)
      have yd:=captured p q t u Ct Cu pg qg pt qu i y ip iy
      have dif:=disagree t u i y ip iy tg ug ⟨x,xr,diff⟩
      have eq:VpPureSign Z w F D U P L b τB t y↔VpPureSign Z w F D U P L b τB u y:=
        (pureTable t ct.2.1 (fun _ h=>h) y yd).trans (pureTable u uC tu y yd).symm
      exact dif.elim (fun h=>h.2 (eq.mp h.1)) (fun h=>h.1 (eq.mpr h.2))
    exact agrees.trans own
  have be:e.map B₀=B:=ZE.1.eq_of_same_members _ _ fun x=>by
    constructor
    · intro xb
      obtain ⟨u,ub,rfl⟩:=(e.full B₀ x).mp xb
      obtain ⟨ur,sign⟩:=(br u).mp ub
      exact (exactBit u ur).mp sign
    · intro xb
      obtain ⟨u,ur,rfl⟩:=(e.full R x).mp (actualSub x xb)
      exact e.mem.mpr ((br u).mpr ⟨ur,(exactBit u ur).mpr xb⟩)
  refine ⟨B₀,Ω,Q,FW,T,S',be,bsub,oΩ,⟨real,qp,fs,tt t T tT,ss t S' tS,?_⟩⟩
  intro x xr
  have xR: M.mem x R:=(real.2 x).mpr (fn0_function_l K xr)
  have rowiff:VpPureSign Z w F D U P L b τB t x↔M.mem x B₀:=((br x).trans (and_iff_right xR)).symm
  exact ⟨(pos t T tT tg x xR).trans rowiff, (neg t S' tS tg x xR).trans (not_congr rowiff)⟩

#print axioms vp_pure_sign_stabilization
end UltimateL.HODSeat.RelativeDegree.Vopenka
