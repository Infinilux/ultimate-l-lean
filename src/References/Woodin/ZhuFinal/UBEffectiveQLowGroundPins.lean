import UBEffectiveQLowCountedPins
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.RouteCol UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

include Z in
theorem eff_Q_empty_seed_finite {w z B:M.Domain}
    (hw:M.IsOmega w)(ze:∀a,¬M.mem a z)(zw:M.mem z w)(seed:Seed (M:=M) z z B):
    M.mem B w:=by
  obtain ⟨p,pp,tc⟩:=seed
  have sp:M.SuccessorOf p z:=fun a=>(pp a).trans
    ⟨fun h=>.inr (h.elim (fun eq=>eq ▸ fun _=>Iff.rfl) (fun eq=>eq ▸ fun _=>Iff.rfl)),fun h=>h.elim (fun az=>(ze a az).elim) (fun same=>Or.inl (Z.1.eq_of_same_members a z same))⟩
  obtain ⟨q,sq,qw⟩:=hw.1.2 z zw
  have pq:p=q:=Z.1.eq_of_same_members _ _ fun a=>(sp a).trans (sq a).symm
  have pw:M.mem p w:=pq.symm ▸ qw
  obtain ⟨D,sd,dw⟩:=hw.1.2 p pw
  have dt:M.TransitiveSet D:=((hw.isOrdinal K).mem dw).transitive
  have pd:M.mem p D:=sd.predecessor_mem
  have zp:M.mem z p:=sp.predecessor_mem
  have bD:M.MemberSubset B D:=tc.2.2 D dt pd
  have db:M.MemberSubset D B:=fun a ad=>((sd a).mp ad).elim
    (fun ap=>tc.1 p tc.2.1 a ap) (fun eq=>(Z.1.eq_of_same_members a p eq).symm ▸ tc.2.1)
  have eq:B=D:=Z.1.eq_of_same_members _ _ fun a=>⟨bD a,db a⟩
  exact eq.symm ▸ dw

include Z in
/-- The two exact construction-stage ordinals can be chosen counted
already in the parameter-free relative constructible base. Their
injections are actual objects of that base, not new symmetric
collapse reals. -/
theorem eff_Q_ground_counted_pins
    {w z H h:M.Domain}
    (hw:M.IsOmega w)(ze:∀a,¬M.mem a z)(zw:M.mem z w)
    (ht:M.TransitiveSet H)(hf:M.IsSetFunctionFromTo J h w H)
    (ho:M.IsSetSurjectiveOnto J h w H)(base:EffQLowBase z H h):
    ∃B α β g j,Seed (M:=M) z z B∧EffQLowPins z H h α β∧
      La_d B g∧La_d B j∧M.IsSetInjectionFromTo J g α w∧M.IsSetInjectionFromTo J j β w:=by
  obtain ⟨p,B,pp,tc,bh,bf⟩:=base
  have s:Seed (M:=M) z z B:=⟨p,pp,tc⟩
  have bw:=eff_Q_empty_seed_finite Z hw ze zw s
  let N:=relativeModel Z B
  let V:=la_model_zf_l B Z s.transitive
  let k:=ZF.modelsKP V
  let I:=kp_pair_l k
  let e:FullMap N M:=⟨Subtype.val,(la_inner_l Z s.transitive).inj,(la_inner_l Z s.transitive).full⟩
  let w0:N.Domain:=⟨w,la_ordinal_l B (ZF.models_kpi_l Z) s.transitive (hw.isOrdinal K)⟩
  let z0:N.Domain:=⟨z,s.contains_left Z⟩
  let B0:N.Domain:=⟨B,la_seed_l B (ZF.models_kpi_l Z)⟩
  let H0:N.Domain:=⟨H,bh⟩
  let h0:N.Domain:=⟨h,bf⟩
  have hw0:N.IsOmega w0:=la_omega_l B Z s.transitive hw
  obtain ⟨B1,s1⟩:=seed_exists V z0 z0
  have eq:B1=B0:=Subtype.ext ((vp_seed_image Z V e s1).unique Z s)
  subst B1
  have bo:N.IsOrdinal B0:=(hw0.isOrdinal k).mem (show N.mem B0 w0 from bw)
  obtain ⟨id,ii,_⟩:=ZF.exists_identityBijection V I B0
  have choice:=la_wellordered_seed_choice_l V s1.transitive bo ii (la_model_all_l Z s.transitive)
  have AC:N.Models ZFC:=⟨V.1,fun a ha=>by cases ha with
    |zf h=>exact V.2 a h
    |choice=>exact choice⟩
  have ht0:N.TransitiveSet H0:=fun a ah b ba=>ht a.val ah b.val ba
  have hf0:N.IsSetFunctionFromTo I h0 w0 H0:=fn0_function_l k
    ((rq_fn_image_l V Z e.map e.inj e.full w0 H0 h0).mpr (fn0_of_function_l K hf))
  have ho0:N.IsSetSurjectiveOnto I h0 w0 H0:=by
    intro a ah
    obtain ⟨i,iw,ia⟩:=ho a.val ah
    obtain ⟨i0,iw0,ei⟩:=(e.full w0 i).mp iw
    have ent:Rd_entry_d (e.map i0) (e.map a) (e.map h0):=ei.symm ▸ ia
    exact ⟨i0,iw0,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1 ..).mpr ent⟩
  obtain ⟨ι,ιf,_⟩:=ZF.exists_rightInverseInjection_of_surjection_from_ordinal V I (hw0.isOrdinal k) hf0 ho0
  have hc0:HCActual w0 H0:=gh_counted_subset V hw0 ht0 ⟨ι,ιf⟩ (fun _ h=>h)
  have bc0:HCActual w0 B0:=hc_nat AC hw0 (show N.mem B0 w0 from bw)
  have wc:N.CardinalLessOrEqual I w0 w0:=ZF.exists_inclusionInjection V I (fun _ h=>h)
  have hhc:HCActual w0 h0:=hc_actual_function AC hw0 wc hf0
    (fun i iw=>hc_nat AC hw0 iw)
    (fun i y iy=>gh_hc_trans H0 hc0 y (hf0.output_mem_of_pairMember iy))
  obtain ⟨α,β,ps,⟨g,gf⟩,⟨j,jf⟩⟩:=eff_Q_counted_low_pins V hw0
    (ZFC.dc_l I AC hw0) s1 bc0 hc0 hhc
    (la_model_all_l Z s.transitive H0) (la_model_all_l Z s.transitive h0)
  exact ⟨B,α.val,β.val,g.val,j.val,s,eff_Q_low_pins_image V Z e ps,g.property,j.property,
    image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gf,
    image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full jf⟩

#print axioms eff_Q_empty_seed_finite
#print axioms eff_Q_ground_counted_pins
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
