import UBDerivedPairDenseAttractor
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
theorem vp_checked_negmem_truth {P L b x a τ p:M.Domain}(O:Cond_order_d M P L P)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)(bg:G b)(pg:G p)
    (e:FullMap M (extension_l M Z P L P G))(ground:∀c,Gval_d M P L P G c (e.map c))
    (ck:Check_d M b x a)
    {T:(extension_l M Z P L P G).Domain}(tv:Qval_d M P L P G τ T)
    (h:PrikryNegMem (M:=M) P L p a τ):¬(extension_l M Z P L P G).mem (e.map x) T:=by
  let φ:Formula 1 2:=.mem (.bound 0) (.bound 1)
  let ρ:Env M 2:=⟨fun i=>[a,τ].get i,fun _=>b⟩
  let η:Env (extension_l M Z P L P G) 2:=⟨fun i=>[e.map x,T].get i,fun _=>T⟩
  have vals i:Qval_d M P L P G (ρ.bound i) (η.bound i):=Fin.cases (vp_checked_value Z O gen bg e ground ck)
    (Fin.cases tv (fun i=>i.elim0)) i
  have force:Forces_d M P L P (.neg φ) ρ p:=(forces_neg_l Z.1 φ ρ p).mpr
    (fun q qp f=>((prikry_negmem_iff Z).mp h) q qp ((forces_mem_l Z.1 (.bound 0) (.bound 1) ρ q).mp f))
  exact (forcing_closed_truth_l Z O gen (.neg φ) (by decide) ρ η vals).mp ⟨p,pg,force⟩

include Z in
theorem vp_pure_signed_projection_sound {w R F X U P L b p0 τT τS τB W Y H Vh p t C x a s:M.Domain}
    (count:∃d:Nat→M.Domain,Function.Surjective d)
    (real:Baire_d I w R)(dc:Dc_d I w)(space:Fseq_space_d I w X F)(words:Fseq_space_d I w Y W)
    (ult:Maximal_d (ℳ:=M) X U)(cc:FilterZF.Cc_d w X U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (p0P:M.mem p0 P)(p0p:Rd_entry_d p p0 L)
    (nt:Name_d M P τT)(ns:Name_d M P τS)(nb:Name_d M P τB)
    (pc:∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (law:VpPairNamesLaw Z P L p0 w R Y W τT τS τB O)
    (ppair:KPair_d M p t C)(ct:MathiasTree Z w F X U t C)
    (sc:M.mem s C)(ts:M.MemberSubset t s)(ck:Check_d M b x a)(xr:M.mem x R)
    (_hf:M.IsSetFunctionFromTo I H F Vh)
    (positive:Bool)
    (read:∀s T,Rd_entry_d s T H→VpPureNodeTree Z w F X U P L b p0 (if positive then τT else τS) s W T)
    (opp:if positive then PrikryNegMem (M:=M) P L p a τB else Mem_force_d M P L P p a τB):
    ¬VpRowProjection Z w Y W H s x:=by
  intro hit
  obtain ⟨T,sT,c,cf,cb,cx⟩:=hit
  obtain ⟨D,dt,sub⟩:=mathias_reroot Z real.1 space ct ts sc
  obtain ⟨r,rpair⟩:=I.total s D
  have pp:=(pc p).mpr ⟨t,C,ppair,ct⟩
  have rp:=(pc r).mpr ⟨s,D,rpair,dt⟩
  have rp':=(order r p).mpr ⟨rp,pp,s,D,t,C,rpair,ppair,ts,sub⟩
  obtain ⟨D',r',dt',rpair',rp'',r0',valid⟩:=vp_pure_branch_fusion Z real.1 dc space words cf cb ult cc O bp top p0P pc order (read s T sT)
  obtain ⟨q,qr,qr'⟩:=vp_same_stem_compatible Z ult pc order rpair rpair' dt dt'
  obtain ⟨enum,onto⟩:=count
  obtain ⟨G,gen,qg⟩:=internal_generic_l O enum onto qr.1 qr.2.1
  have rg:=gen.upward q r qg rp qr.2.2
  have rg':=gen.upward q r' qg rp'' qr'.2.2
  have pg:=gen.upward r p rg pp rp'
  have p0g:=gen.upward p p0 pg p0P p0p
  have bg:=gen.upward q b qg bp (top q qr.1)
  let ZE:=preserves_zf_l O Z gen
  let KE:=ZF.modelsKP ZE
  obtain ⟨em,cm,full,inj⟩:=check_map_l O Z gen bg
  let e:FullMap M (extension_l M Z P L P G):=⟨em,inj,full⟩
  have ground a:Gval_d M P L P G a (e.map a):=(gval_check_map_l O Z gen bg em cm a (em a)).mpr rfl
  obtain ⟨T,tv⟩:=name_value_l (R:=L) (z:=P) (U:=G) nt
  obtain ⟨S,sv⟩:=name_value_l (R:=L) (z:=P) (U:=G) ns
  obtain ⟨B,bv⟩:=name_value_l (R:=L) (z:=P) (U:=G) nb
  have actual:=law G gen p0g e ground T S B tv sv bv
  have xf:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full cf
  have left:=(vp_literal_left_projection_image Z ZE e).mp cx
  obtain ⟨pos,neg,cover⟩:=actual.2.2.2 (e.map x) (e.mem.mpr xr)
  cases positive with
  | true =>
    have br:=valid G gen rg' e ground T (by simpa using tv)
    have mem:=pos.mp ⟨e.map c,xf,br,left⟩
    exact (vp_checked_negmem_truth Z O gen bg pg e ground ck bv (by simpa using opp)) mem
  | false =>
    have br:=valid G gen rg' e ground S (by simpa using sv)
    exact (neg.mp ⟨e.map c,xf,br,left⟩) (vp_checked_mem_truth Z O gen bg pg e ground ck bv (by simpa using opp))

#print axioms vp_checked_negmem_truth
#print axioms vp_pure_signed_projection_sound
end UltimateL.HODSeat.RelativeDegree.Vopenka
