import ColumnLCFDScopedOD
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {L:Structure.{0}} (C:L.Models ZFC)
local_alias "ZL" => ZFC.models_zf_l C
local_alias "IL" => kp_pair_l (ZF.modelsKP ZL)

set_predicate LCGXRankedTarget / lcGXRankedTarget_m (w R Ar J Q H c len T idx z o κ G γ Y A) in L using C,ZL,IL,ZL.1 :=
  ⟪∀r,r∈A↔r∈R∧∃x∈R,∃v∈R,GhSplit(w,r,x,v)∧∃i∈κ,rd_entry0_sat_l(r,i,G)∧
    ((i∈γ∧∃B,rd_entry0_sat_l(i,B,Y)∧LCGXWitnessCode(w,R,Ar,J,Q,H,c,len,T,idx,z,o,B,v))∨
      (i∉γ∧LCGXWitnessCode(w,R,Ar,J,Q,H,c,len,T,idx,z,o,len,v)))⟫

theorem gx_ranked_target_exists (w R Ar J Q H c len T idx z o κ G γ Y:L.Domain):
    ∃A,LCGXRankedTarget C w R Ar J Q H c len T idx z o κ G γ Y A:=by
  obtainₛ A,ar:=⟪r∈R | ∃x∈R,∃v∈R,GhSplit(w,r,x,v)∧∃i∈κ,rd_entry0_sat_l(r,i,G)∧
    ((i∈γ∧∃B,rd_entry0_sat_l(i,B,Y)∧LCGXWitnessCode(w,R,Ar,J,Q,H,c,len,T,idx,z,o,B,v))∨
      (i∉γ∧LCGXWitnessCode(w,R,Ar,J,Q,H,c,len,T,idx,z,o,len,v)))⟫
  exact ⟨A,ar⟩

variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 5000000

theorem local_gx_ranked_target_od {S w R x d q p:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    {v B Ar J Q H c len T idx z o κ G γ Y:(hb_model_l Z q).Domain}
    (od:∀i:Fin 16,Ob_d p ([v,B,Ar,J,Q,H,c,len,T,idx,z,o,κ,G,γ,Y].get i).val):
    ∃A,LCGXRankedTarget (hb_model_zfc_l Z q) v B Ar J Q H c len T idx z o κ G γ Y A∧Ob_d p A.val:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨A,ar⟩:=gx_ranked_target_exists C v B Ar J Q H c len T idx z o κ G γ Y
  let φ:UnarySchema 16:=⟨closedₛ lcGXRankedTarget_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)
    (.bound 13) (.bound 14) (.bound 15) (.bound 16) .newest⟩
  let ρ:Env N 16:=⟨fun i=>[v,B,Ar,J,Q,H,c,len,T,idx,z,o,κ,G,γ,Y].get i,fun _=>v⟩
  refine ⟨A,ar,?_⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ od A
  intro A'
  have rd:φ.denote ρ A'↔LCGXRankedTarget C v B Ar J Q H c len T idx z o κ G γ Y A':=by
    simp only [φ,ρ,schema_eval,lcGXRankedTarget_sat_l C];rfl
  exact rd.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun r=>(h r).trans (ar r).symm,fun eq=>eq.symm ▸ ar⟩

theorem local_gx_ranked_code {S w R x d q p T0:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (no:¬(vp_ambient_failure_at 1).denote (⟨fun i=>[S,w,d,T0].get i,fun _=>p⟩:Env M 4) p)
    (space:Fseq_space_d I w w T0)
    {v B Ar J Q H c len T idx z o κ F G U γ Y P a b t u:(hb_model_l Z q).Domain}
    (vw:v.val=w) (dd:B.val=d) (tt:T.val=T0)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v B)
    (finite:Fseq_space_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v v T)
    (number:Gs_number_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) v T idx)
    (zw:(hb_model_l Z q).mem z v) (ow:(hb_model_l Z q).mem o v)
    (top:LCGXLarge (hb_model_zfc_l Z q) v B Ar J Q H c len T z o len)
    (od:∀i:Fin 16,Ob_d p ([v,B,Ar,J,Q,H,c,len,T,idx,z,o,κ,G,γ,Y].get i).val)
    (uo:Ob_d p U.val)
    (oκ:(hb_model_l Z q).IsOrdinal κ)
    (ff:(hb_model_l Z q).IsSetFunction (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) F)
    (onto:∀i,(hb_model_l Z q).mem i κ→∃y,(hb_model_l Z q).mem y B∧Rd_entry_d y i F)
    (gc:VpPairNorm (hb_model_zf_l Z q) v B κ F G)
    (resp:GhResponses (M:=hb_model_l Z q) v B P)
    (tags:GhTags (M:=hb_model_l Z q) B a b t u)
    (prog:GhPrograms (hb_model_zf_l Z q) v B κ G P a b t u U)
    (total:∀i,(hb_model_l Z q).mem i γ→∃A,Rd_entry_d i A Y)
    (large:∀i A,(hb_model_l Z q).mem i γ→Rd_entry_d i A Y→
      LCGXLarge (hb_model_zfc_l Z q) v B Ar J Q H c len T z o A):
    ∃A e,LCGXRankedTarget (hb_model_zfc_l Z q) v B Ar J Q H c len T idx z o κ G γ Y A∧
      (hb_model_l Z q).mem e B∧GhSafe (M:=hb_model_l Z q) B U A e∧
      ∀i,(hb_model_l Z q).mem i κ→GhMeets (M:=hb_model_l Z q) B G U e i:=by
  let N:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let C:=hb_model_zfc_l Z q
  obtain ⟨A,ar,ao⟩:=local_gx_ranked_target_od Z real ord xr deg pair so do' od
  have unique r i j (ri:Rd_entry_d r i G) (rj:Rd_entry_d r j G):i=j:=by
    obtain ⟨_,_,x,_,y,_,spl,xi⟩:=(gc.2 r i).mp ri
    obtain ⟨_,_,x',_,y',_,spl',xj⟩:=(gc.2 r j).mp rj
    obtain ⟨rfl,rfl⟩:=gh_split_eq W br.1 spl spl'
    exact ff.2 x i j xi xj
  have gs i (ik:N.mem i κ):∃r,N.mem r B∧Rd_entry_d r i G:=by
    obtain ⟨x,xr,xi⟩:=onto i ik
    obtain ⟨r,rr,spl⟩:=gh_split_pair W br xr xr
    exact ⟨r,rr,(gc.2 r i).mpr ⟨rr,ik,x,xr,x,xr,spl,xi⟩⟩
  have hit i (ik:N.mem i κ):∃r,N.mem r B∧N.mem r A∧Rd_entry_d r i G:=by
    obtain ⟨x,xr,xi⟩:=onto i ik
    by_cases ig:N.mem i γ
    · obtain ⟨E,ie⟩:=total i ig
      obtain ⟨v',code⟩:=gx_witness_code_exists C br number zw ow (large i E ig ie)
      obtain ⟨r,rr,spl⟩:=gh_split_pair W br xr code.1
      have ri:Rd_entry_d r i G:=(gc.2 r i).mpr ⟨rr,ik,x,xr,v',code.1,spl,xi⟩
      exact ⟨r,rr,(ar r).mpr ⟨rr,x,xr,v',code.1,spl,i,ik,ri,.inl ⟨ig,E,ie,code⟩⟩,ri⟩
    · obtain ⟨v',code⟩:=gx_witness_code_exists C br number zw ow top
      obtain ⟨r,rr,spl⟩:=gh_split_pair W br xr code.1
      have ri:Rd_entry_d r i G:=(gc.2 r i).mpr ⟨rr,ik,x,xr,v',code.1,spl,xi⟩
      exact ⟨r,rr,(ar r).mpr ⟨rr,x,xr,v',code.1,spl,i,ik,ri,.inr ⟨ig,code⟩⟩,ri⟩
  obtain ⟨e,er,safe,hits⟩:=local_partial_cover Z real ord xr deg pair so do' no space vw dd tt br finite
    (od 12) (od 13) uo ao oκ unique gs resp tags prog hit
  exact ⟨A,e,ar,er,safe,hits⟩

#print axioms gx_ranked_target_exists
#print axioms local_gx_ranked_target_od
#print axioms local_gx_ranked_code
end UltimateL.RouteCol.LCFD
