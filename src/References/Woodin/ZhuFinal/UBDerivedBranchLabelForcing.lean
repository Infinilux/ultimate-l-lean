import UBDerivedBranchDeckLabels
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
theorem vp_deck_digit_accepted {Q L b τ p i a:M.Domain} (O:Cond_order_d M Q L Q)
    {G:M.Domain→Prop} (gen:Generic_d M Q L Q G) (bg:G b) (pg:G p)
    (e:FullMap M (extension_l M Z Q L Q G)) (ground:∀ x,Gval_d M Q L Q G x (e.map x))
    {h:(extension_l M Z Q L Q G).Domain} (hv:Qval_d M Q L Q G τ h)
    (f:VpForcedDeckDigit Q L i a b τ p):Rd_entry_d (e.map i) (e.map a) h := by
  obtain ⟨u,v,ci,ca,force⟩:=f
  have val x t (ck:Check_d M b x t):Qval_d M Q L Q G t (e.map x):=by
    obtain ⟨y,ty⟩:=name_value_l (R:=L) (z:=Q) (U:=G)
      (check_name_l M (check_range_l M Z) (gen.proper b bg).1 ck)
    exact ((ground x).unique_l O Z gen ⟨b,t,bg,ck,ty⟩).symm ▸ ty
  let η:Env (extension_l M Z Q L Q G) 3:=⟨fun j=>[e.map i,e.map a,h].get j,fun _=>h⟩
  let ρ:Env M 3:=⟨fun j=>[u,v,τ].get j,fun _=>u⟩
  have vs j:Qval_d M Q L Q G (ρ.bound j) (η.bound j):=Fin.cases (val i u ci)
    (Fin.cases (val a v ca) (Fin.cases hv (fun j=>Fin.elim0 j))) j
  have truth:Formula.satisfies η vpDeckForceDigit:=(forcing_closed_truth_l Z O gen vpDeckForceDigit
    vpDeckForceDigit_closed ρ η vs).mp ⟨p,pg,force⟩
  exact (rd_entry0_sat_l (preserves_zf_l O Z gen).1 η (.bound 0) (.bound 1) (.bound 2)).mp truth

include Z in
theorem vp_deck_digit_condition {Q L b τ i a:M.Domain} (O:Cond_order_d M Q L Q)
    {G:M.Domain→Prop} (gen:Generic_d M Q L Q G) (bg:G b)
    (e:FullMap M (extension_l M Z Q L Q G)) (ground:∀ x,Gval_d M Q L Q G x (e.map x))
    {h:(extension_l M Z Q L Q G).Domain} (hv:Qval_d M Q L Q G τ h)
    (f:Rd_entry_d (e.map i) (e.map a) h) :
    ∃ p,G p∧Below_d M Q L Q p b∧VpForcedDeckDigit Q L i a b τ p := by
  obtain ⟨u,ci,nu,_⟩:=zf_check_l M Z (gen.proper b bg).1 i
  obtain ⟨v,ca,nv,_⟩:=zf_check_l M Z (gen.proper b bg).1 a
  have val x t (ck:Check_d M b x t):Qval_d M Q L Q G t (e.map x):=by
    obtain ⟨y,ty⟩:=name_value_l (R:=L) (z:=Q) (U:=G)
      (check_name_l M (check_range_l M Z) (gen.proper b bg).1 ck)
    exact ((ground x).unique_l O Z gen ⟨b,t,bg,ck,ty⟩).symm ▸ ty
  let η:Env (extension_l M Z Q L Q G) 3:=⟨fun j=>[e.map i,e.map a,h].get j,fun _=>h⟩
  let ρ:Env M 3:=⟨fun j=>[u,v,τ].get j,fun _=>u⟩
  have vs j:Qval_d M Q L Q G (ρ.bound j) (η.bound j):=Fin.cases (val i u ci)
    (Fin.cases (val a v ca) (Fin.cases hv (fun j=>Fin.elim0 j))) j
  have truth:Formula.satisfies η vpDeckForceDigit:=(rd_entry0_sat_l (preserves_zf_l O Z gen).1 η (.bound 0) (.bound 1) (.bound 2)).mpr f
  obtain ⟨q,qg,force⟩:=(forcing_closed_truth_l Z O gen vpDeckForceDigit vpDeckForceDigit_closed ρ η vs).mpr truth
  obtain ⟨p,pg,pq,pb⟩:=gen.directed q b qg bg
  have pp:=gen.proper p pg
  have names j:Name_d M Q (ρ.bound j):=Fin.cases nu (Fin.cases nv (Fin.cases (qval_name_l hv) (fun j=>Fin.elim0 j))) j
  exact ⟨p,pg,⟨pp.1,pp.2,pb⟩,u,v,ci,ca,
    (forces_closed_regular_l O Z vpDeckForceDigit vpDeckForceDigit_closed ρ names).1 q p (gen.proper q qg).1 ⟨pp.1,pp.2,pq⟩ force⟩

#print axioms vp_deck_digit_accepted
#print axioms vp_deck_digit_condition
end UltimateL.HODSeat.RelativeDegree.Vopenka
