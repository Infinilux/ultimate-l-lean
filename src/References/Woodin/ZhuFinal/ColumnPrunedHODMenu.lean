import ColumnPrunedClockSchedule
import ColumnPrunedHODSource
import YesMetaZFC.SetTheory.InnerModel.TransitiveClass

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

structure PrunedClockMenu (R cap I0 X F P:M.Domain):Prop where
  fn:M.IsSetFunctionFromTo J F X P
  domain:∀t,M.mem t X↔∃lam,M.mem lam I0∧∃i,M.mem i lam∧KPair_d M t lam i
  small:∀t S,Rd_entry_d t S F→∃mu,M.mem mu cap∧M.MemberSubset S mu
  nonempty:∀t S,Rd_entry_d t S F→∃x,M.mem x R∧PrunedCellPay S x
  disjoint:∀lam i j t u S T x,KPair_d M t lam i→KPair_d M u lam j→Rd_entry_d t S F→Rd_entry_d u T F→
      M.mem x R→PrunedCellPay S x→PrunedCellPay T x→i=j
  schedule:M.mem cap I0 ∨ ∃rho H,M.mem rho I0∧M.mem rho cap∧M.IsSetFunctionFromTo J H rho I0∧
      (∀i lam,Rd_entry_d i lam H→M.mem lam cap)∧
      ∀a,M.mem a cap→∃i lam,M.mem i rho∧Rd_entry_d i lam H∧M.mem a lam

include Z in
/-- A genuine HOD of the ordinal diagram supplies a single actual menu
of all small disjoint first-hit cells. All semantic reads hold in the
surrounding model, whose delta is the true cardinal. -/
theorem pruned_hod_menu {w R cap B κ U E C L p Q:M.Domain}
    (hw:M.IsOmega w) (capCard:M.IsLimitCardinal J cap) (wc:M.mem w cap)
    (noc:¬∃F,M.IsSetFunctionFromTo J F w cap∧∀a,M.mem a cap→∃i y,M.mem i w∧Rd_entry_d i y F∧M.mem a y)
    (oκ:M.IsOrdinal κ) (uκ:M.MemberSubset U κ) (pu:M.mem p U) (wf:Wf_rel_d U E)
    (words:Fseq_space_d J w w Q) (labs:∀b t,Rd_entry_d b t L→M.mem t Q)
    (root:∀x,M.mem x R→∀V,Bsem_d J U E C L x V→(M.mem p V↔M.mem x B))
    (noSmall:∀μ P,M.mem μ cap→M.MemberSubset P μ→
      (∀x,M.mem x R→(M.mem x B↔PrunedCellPay P x))→False):
    ∃I0 X F P,PrunedClockMenu Z R cap I0 X F P:=by
  obtain ⟨G,C',L',gw,cs,et,lt,prune,transfer⟩:=pruned_typed_source Z (R:=R) (C:=C) hw oκ uκ wf words labs
  obtain ⟨q,hU,hG,hC,hL⟩:=pruned_diagram_hod Z hw oκ uκ cs et lt
  let H:=hb_model_l Z q
  let W:=hb_model_zf_l Z q
  let AC:=hb_model_zfc_l Z q
  let k:=ZF.modelsKP W
  let I:=kp_pair_l k
  let e:FullMap H M:=⟨Subtype.val,fun _ _ eq=>Subtype.ext eq,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have im:Im_d e.map:=⟨e.inj,e.full,fun a oa=>⟨⟨a,ha_ordinal_l Z false q oa⟩,rfl⟩⟩
  let w0:H.Domain:=⟨w,ha_ordinal_l Z false q (hw.isOrdinal K)⟩
  let cap0:H.Domain:=⟨cap,ha_ordinal_l Z false q capCard.1.1⟩
  let κ0:H.Domain:=⟨κ,ha_ordinal_l Z false q oκ⟩
  let U0:H.Domain:=⟨U,hU⟩
  let G0:H.Domain:=⟨G,hG⟩
  let C0:H.Domain:=⟨C',hC⟩
  let L0:H.Domain:=⟨L',hL⟩
  let p0:H.Domain:=⟨p,ha_ordinal_l Z false q (oκ.mem (uκ p pu))⟩
  obtain ⟨w1,hw1⟩:=ZF.exists_omega W
  have ew:e.map w1=w:=(image_omega_kp_l e.map e.inj e.full W K hw1).eq_l Z.1 hw
  have w1w:e.map w1=e.map w0:=ew
  have hw0:=e.inj w1w ▸ hw1
  have wc0:H.mem w0 cap0:=e.mem.mp wc
  have cardDown (a:H.Domain) (ca:M.IsCardinal J (e.map a)):H.IsCardinal I a:=by
    refine ⟨(KP.kp_ord_image_l k K e.map e.inj e.full).mpr ca.1,fun b ba eq=>?_⟩
    obtain ⟨f,fb⟩:=eq
    exact ca.2 _ (e.mem.mpr ba) ⟨e.map f,
      image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full fb.1,
      Wadge.move_onto W Z e.inj e.full fb.2⟩
  have card0:H.IsLimitCardinal I cap0:=by
    refine ⟨cardDown cap0 capCard.1,fun a ac=>?_⟩
    obtain ⟨mu,mc,cm,am⟩:=capCard.2 (e.map a) (e.mem.mpr ac)
    obtain ⟨b,eb⟩:=im.ord mu cm.1
    exact ⟨b,e.mem.mp (eb.symm ▸ mc),cardDown b (eb.symm ▸ cm),e.mem.mp (eb.symm ▸ am)⟩
  have noc0:¬∃F,H.IsSetFunctionFromTo I F w0 cap0∧∀a,H.mem a cap0→∃i y,H.mem i w0∧Rd_entry_d i y F∧H.mem a y:=by
    rintro ⟨F,ff,cof⟩
    apply noc
    refine ⟨e.map F,KP.kp_function_from_to_image_l k K e.map e.inj e.full ff,?_⟩
    intro a ac
    obtain ⟨a0,ac0,rfl⟩:=(e.full cap0 a).mp ac
    obtain ⟨i,y,iw,iy,ay⟩:=cof a0 ac0
    exact ⟨e.map i,e.map y,e.mem.mpr iw,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mp iy,
      e.mem.mpr ay⟩
  obtain ⟨I0,clocks,schedule⟩:=pruned_clock_schedule W AC hw0 card0 wc0 noc0
  obtain ⟨Q0,words0⟩:=ZF.fseq_space_exists_l I W hw0 w0
  have qi:=image_fseq_l W Z e.map e.inj e.full hw0 hw words0
  have eqQ:e.map Q0=Q:=Z.1.eq_of_same_members _ _ fun x=>(qi x).trans (words x).symm
  have labs0 b t (bt:Rd_entry_d b t L0):H.mem t Q0:=e.mem.mp (eqQ.symm ▸ (by
    obtain ⟨r,br,rl⟩:=(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mp bt
    obtain ⟨a,ak,s,as,n,nw,sf⟩:=lt r rl
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M br as
    exact (words _).mpr ⟨n,nw,fn0_function_l K sf⟩))
  have oκ0:H.IsOrdinal κ0:=(KP.kp_ord_image_l k K e.map e.inj e.full).mpr oκ
  have uκ0:H.MemberSubset U0 κ0:=(image_subset_iff_l e.map e.inj e.full).mp uκ
  have pu0:H.mem p0 U0:=e.mem.mp pu
  have clockSub lam (li:M.mem lam (e.map I0)):M.MemberSubset lam cap:=by
    obtain ⟨lam0,li0,rfl⟩:=(e.full I0 lam).mp li
    exact (image_subset_iff_l e.map e.inj e.full).mpr (clocks lam0 li0).2.2
  have gateExists lam (li:M.mem lam (e.map I0)):∃a,PrunedGateGood Z q cap R U G E C L lam a:=by
    obtain ⟨lam0,li0,rfl⟩:=(e.full I0 lam).mp li
    obtain ⟨wl,reg,le⟩:=clocks lam0 li0
    obtain ⟨a,au,read⟩:=pruned_regular_cell_source Z W e AC (U:=U0) (G:=G0) (C':=C0) (L':=L0) (C:=C) hw0 wl reg card0 le oκ0 uκ0 pu0 wf gw words0 labs0
      prune transfer root noSmall
    refine ⟨e.map a,e.mem.mpr au,?_⟩
    intro i il
    obtain ⟨i0,il0,rfl⟩:=(e.full lam0 i).mp il
    obtain ⟨P,mu,mc,pm,law,ne⟩:=read i0 il0
    exact ⟨e.map P,⟨e.map mu,e.mem.mpr mc,(image_subset_iff_l e.map e.inj e.full).mpr pm⟩,
      oa_bracket_l.mp (ha_oa_l P.property),law,ne⟩
  obtain ⟨X,_A,F,P,_af,ff,xd,small,ne,disj⟩:=pruned_cell_family Z oκ uκ wf capCard.1.1 clockSub gateExists
  refine ⟨e.map I0,X,F,P,ff,xd,small,ne,disj,?_⟩
  rcases schedule with cc|⟨rho,H0,ri,rc,hf,bound,cof⟩
  · exact .inl (e.mem.mpr cc)
  · refine .inr ⟨e.map rho,e.map H0,e.mem.mpr ri,e.mem.mpr rc,
      KP.kp_function_from_to_image_l k K e.map e.inj e.full hf,?_,?_⟩
    · intro i lam il
      obtain ⟨i0,lam0,il0,rfl,rfl⟩:=image_entry_pull_l k Z.1 e.map e.inj e.full il
      exact e.mem.mpr (bound i0 lam0 il0)
    · intro a ac
      obtain ⟨a0,ac0,rfl⟩:=(e.full cap0 a).mp ac
      obtain ⟨i,lam,ir,il,al⟩:=cof a0 ac0
      exact ⟨e.map i,e.map lam,e.mem.mpr ir,
        (image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 _ _ _).mp il,e.mem.mpr al⟩
#print axioms pruned_hod_menu
end UltimateL.RouteCol
