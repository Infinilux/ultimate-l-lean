import UBDerivedProbePairTruth
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 3000000

noncomputable def vpComplementHCFormula : Formula 1 7 :=
  vp_complement_hc_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
theorem vpComplementHCFormula_closed:vpComplementHCFormula.FreeClosed:=by
  exact vp_complement_hc_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl

include Z in
theorem vp_pair_name_condition {P L b w R Y F:M.Domain}(O:Cond_order_d M P L P)
    (bp:M.mem b P)(top:∀p,M.mem p P→Rd_entry_d p b L)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)(bg:G b)
    (e:FullMap M (extension_l M Z P L P G))(ground:∀a,Gval_d M P L P G a (e.map a))
    {T S B:(extension_l M Z P L P G).Domain}
    (truth:VpComplementHC (preserves_zf_l O Z gen) (e.map w) (e.map R) (e.map Y) (e.map F) T S B):
    ∃ τT τS τB p0,Name_d M P τT∧Name_d M P τS∧Name_d M P τB∧G p0∧M.mem p0 P∧
      Qval_d M P L P G τT T∧Qval_d M P L P G τS S∧Qval_d M P L P G τB B∧
      ∀ H,(hg:Generic_d M P L P H)→H p0→
        ∀ (k:FullMap M (extension_l M Z P L P H)),(∀a,Gval_d M P L P H a (k.map a))→
        ∀ T' S' B',Qval_d M P L P H τT T'→Qval_d M P L P H τS S'→Qval_d M P L P H τB B'→
          VpComplementHC (preserves_zf_l O Z hg) (k.map w) (k.map R) (k.map Y) (k.map F) T' S' B':=by
  obtain ⟨nw,wc,wn,_⟩:=zf_check_l M Z bp w
  obtain ⟨nr,rc,rn,_⟩:=zf_check_l M Z bp R
  obtain ⟨ny,yc,yn,_⟩:=zf_check_l M Z bp Y
  obtain ⟨nf,fc,fn,_⟩:=zf_check_l M Z bp F
  obtain ⟨τT,nt,tv⟩:=value_name_l T
  obtain ⟨τS,ns,sv⟩:=value_name_l S
  obtain ⟨τB,nb,bv⟩:=value_name_l B
  let ρ:Env M 7:=⟨fun i=>[nw,nr,ny,nf,τT,τS,τB].get i,fun _=>b⟩
  let η:Env (extension_l M Z P L P G) 7:=⟨fun i=>[e.map w,e.map R,e.map Y,e.map F,T,S,B].get i,fun _=>T⟩
  have vals i:Qval_d M P L P G (ρ.bound i) (η.bound i):=Fin.cases (vp_checked_value Z O gen bg e ground wc)
    (Fin.cases (vp_checked_value Z O gen bg e ground rc) (Fin.cases (vp_checked_value Z O gen bg e ground yc)
      (Fin.cases (vp_checked_value Z O gen bg e ground fc) (Fin.cases tv (Fin.cases sv (Fin.cases bv (fun i=>i.elim0))))))) i
  have sat:Formula.satisfies η vpComplementHCFormula:=
    (vp_complement_hc_sat_l (preserves_zf_l O Z gen) η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mpr truth
  obtain ⟨p0,pg,pf⟩:=(forcing_closed_truth_l Z O gen vpComplementHCFormula vpComplementHCFormula_closed ρ η vals).mpr sat
  refine ⟨τT,τS,τB,p0,nt,ns,nb,pg,(gen.proper p0 pg).1,tv,sv,bv,?_⟩
  intro H hg hp k kg T' S' B' tv' sv' bv'
  have bg':H b:=hg.upward p0 b hp bp (top p0 (gen.proper p0 pg).1)
  let ξ:Env (extension_l M Z P L P H) 7:=⟨fun i=>[k.map w,k.map R,k.map Y,k.map F,T',S',B'].get i,fun _=>T'⟩
  have vals' i:Qval_d M P L P H (ρ.bound i) (ξ.bound i):=Fin.cases (vp_checked_value Z O hg bg' k kg wc)
    (Fin.cases (vp_checked_value Z O hg bg' k kg rc) (Fin.cases (vp_checked_value Z O hg bg' k kg yc)
      (Fin.cases (vp_checked_value Z O hg bg' k kg fc) (Fin.cases tv' (Fin.cases sv' (Fin.cases bv' (fun i=>i.elim0))))))) i
  exact (vp_complement_hc_sat_l (preserves_zf_l O Z hg) ξ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mp
    ((forcing_closed_truth_l Z O hg vpComplementHCFormula vpComplementHCFormula_closed ρ ξ vals').mp ⟨p0,hp,pf⟩)

#print axioms vp_pair_name_condition
end UltimateL.HODSeat.RelativeDegree.Vopenka
