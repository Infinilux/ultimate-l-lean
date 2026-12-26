import UBDerivedBranchCondition
import UBDerivedFiniteFubiniStay
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
set_option maxHeartbeats 4000000

set_predicate VpRowProjection / vp_row_projection_m (w Y W H t x) in M using I,Z.1 :=
  ⟪∃T,rd_entry0_sat_l(t,T,H)∧Tp_projection_d(w,w,Y,W,T,x)⟫

include Z in
theorem vp_local_projection_stable {w F X U P L b p0 τ t W Y H Vh x E:M.Domain}
    (count:∃d:Nat→M.Domain,Function.Surjective d)
    (hw:M.IsOmega w)(dc:Dc_d I w)(space:Fseq_space_d I w X F)(words:Fseq_space_d I w Y W)
    (ult:Maximal_d (ℳ:=M) X U)(cc:FilterZF.Cc_d w X U)
    (O:Cond_order_d M P L P)(bp:M.mem b P)(top:∀q,M.mem q P→Rd_entry_d q b L)
    (p0P:M.mem p0 P)(nt:Name_d M P τ)
    (pc:∀p,M.mem p P↔MathiasCondition Z w F X U p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (edge:∀s q v,ChoiceNext E s q v↔M.mem s F∧M.mem q X∧M.mem v F∧Fseq_end_d I w v s q)
    (hf:M.IsSetFunctionFromTo I H F Vh)
    (law:∀t T,Rd_entry_d t T H→VpPureNodeTree Z w F X U P L b p0 τ t W T)
    (hit:VpRowProjection Z w Y W H t x):
    ∃A,M.mem A U∧∀q s,M.mem q A→ChoiceNext E t q s→VpRowProjection Z w Y W H s x:=by
  obtain ⟨T,tT,a,af,ab,ax⟩:=hit
  obtain ⟨C,p,ct,ppair,pp,p0p,valid⟩:=vp_pure_branch_fusion Z hw dc space words af ab ult cc O bp top p0P pc order (law t T tT)
  obtain ⟨A,au,sons⟩:=ct.2.2.2.2 t ct.2.1 (fun _ h=>h)
  refine ⟨A,au,fun q s qa next=>?_⟩
  obtain ⟨qx,v,vc,vf,ve⟩:=(sons q).mp qa
  obtain rfl:=fseq_end_rebuild_l I Z.1 ((edge t q s).mp next).2.2.2 ve
  obtain ⟨D,dt,sub⟩:=mathias_reroot Z hw space ct (ve.subset_l I) vc
  obtain ⟨r,rpair⟩:=I.total s D
  have rp:=(pc r).mpr ⟨s,D,rpair,dt⟩
  have rp' := (order r p).mpr ⟨rp,pp,s,D,t,C,rpair,ppair,ve.subset_l I,sub⟩
  have r0:=O.2 r p p0 rp pp p0P rp' p0p
  obtain ⟨T',tVh,sT⟩:=hf.2.2 s vf
  have aT':=vp_local_branch_from_condition Z count O bp top rp r0 nt rpair dt (law s T' sT) (by
    intro H hg hr k kg U tv
    exact valid H hg (hg.upward r p hr pp rp') k kg U tv)
  exact ⟨T',sT,a,af,aT',ax⟩

#print axioms vp_local_projection_stable
end UltimateL.HODSeat.RelativeDegree.Vopenka
