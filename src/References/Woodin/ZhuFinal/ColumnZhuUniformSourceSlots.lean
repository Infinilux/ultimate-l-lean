import ColumnZhuRankWindowChoose
import UBEffectiveDigitNameImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(j:FullMap M N)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KN" => ZF.modelsKP W
local_alias "J" => kp_pair_l KN
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

include Z in
/-- For the actual native fixed trace source, ALL thirty upper
source fields belong to the genuine limit-rank range once the original
checked source packet does. The symmetric realset, canonical analytic
poset and weighted name are reconstructed in THAT rank, and X is a
literal subset of the captured symmetric realset. No rank bound on
arbitrary witnesses or arbitrary formulas is used. -/
theorem zhu_gtg_uniform_source_slots {m V:N.Domain}(s:ZhuRankRange W j m V)
    {v:Fin 30→N.Domain}{R source:N.Domain}
    (read:ZhuGTGSourceInnerRead W v R source)(sourceV:N.mem source V):
    N.mem R V∧∀i,N.mem (v i) V:=by
  have tr:=v_transitive_l J s.rank
  obtain ⟨dp,sp,cl,tl,pk,least,earlier,fr,tests,typed⟩:=read
  let a:Fin 7→N.Domain:=fun i=>[v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i
  have am:=zhu_actual_tuple_members tr sourceV sp
  have vm24:N.mem (v 24) V:=am 0
  have first18:=zhu_actual_tuple_members tr vm24 dp
  have first25 (i:Fin 30)(h:i.val<25):N.mem (v i) V:=by
    by_cases h0:i.val<18
    · exact first18 ⟨i.val,h0⟩
    · have cases:i=18∨i=19∨i=20∨i=21∨i=22∨i=23∨i=24:=by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact am 1
      · exact am 2
      · exact am 3
      · exact am 4
      · exact am 5
      · exact am 6
      · exact am 0
  have pre (i:Fin 25):∃b:M.Domain,j.map b=v ⟨i.val,by omega⟩:=(s.range _).mp
    (first25 ⟨i.val,by omega⟩ i.isLt)
  let u:Fin 25→M.Domain:=fun i=>(pre i).choose
  have ue i:j.map (u i)=v ⟨i.val,by omega⟩:=(pre i).choose_spec
  obtain ⟨w,hw⟩:=ZF.exists_omega Z
  obtain ⟨U0,B0,rows,hw',ol,pp,qp,cp,fs,tree,nr,rf,df,rr,dr⟩:=cl.1
  have we:j.map w=v 0:=(image_omega_kp_l j.map j.inj j.full Z KN hw).eq_l W.1 hw'
  have wu:w=u 0:=j.inj (we.trans (ue 0).symm)
  have hw0:M.IsOmega (u 0):=wu ▸ hw
  obtain ⟨B,real⟩:=baire_exists_l I Z hw0
  have Rsub:N.MemberSubset R (j.map B):=by
    intro r hr
    have fn:N.IsSetFunctionFromTo J r (j.map (u 0)) (j.map (u 0)):=
      (ue 0).symm ▸ fn0_function_l KN (typed.1 r hr)
    obtain ⟨f,fe,ff⟩:=zhu_rank_range_fn Z W j s fn
    exact fe ▸ j.mem.mpr ((real.2 f).mpr ff)
  obtain ⟨R0,Re⟩:=zhu_rank_range_subset W j s Rsub
  have rv:N.mem R V:=(s.range _).mpr ⟨R0,Re⟩
  have typed0:∀x,M.mem x R0→M.IsSetFunctionFromTo I x (u 0) (u 0):=by
    intro x hx
    have h:Fn0_d (j.map (u 0)) (j.map (u 0)) (j.map x):=
      (ue 0).symm ▸ typed.1 (j.map x) (Re ▸ j.mem.mpr hx)
    exact fn0_function_l K ((image_fn0_weak_iff_l K W.1 j.map j.inj j.full).mpr h)
  have np:Npair_d I (u 0) (u 4):=vp_npair_reflect Z W j (by rw [ue,ue];exact fr.2.2.2.2.2.1)
  have law:ZhuStablePosetRead W (j.map (u 0)) (j.map R0) (j.map (u 1)) (j.map (u 3))
      (j.map (u 4)) (j.map (u 5)) (j.map (u 6)) (v 25) (v 26) (v 27):=by
    rw [ue,Re,ue,ue,ue,ue,ue];exact tl.2.2.2.2.2.1
  obtain ⟨qr,vr,orr,nt,rows'⟩:=law
  obtain ⟨Q0,V0,eqQ,eqV,ord0,qr0,or0⟩:=eff_coded_common W Z j typed0 np qr orr vr
  have v25:N.mem (v 25) V:=(s.range _).mpr ⟨Q0,eqQ⟩
  have v26:N.mem (v 26) V:=(s.range _).mpr ⟨V0,eqV⟩
  have bp:M.mem (u 3) Q0:=j.mem.mp (eqQ.symm ▸ (ue 3).symm ▸ tl.2.2.2.2.2.2.2.1)
  obtain ⟨τ0,nm⟩:=eff_digit_name_exists Z (w:=u 0) (R:=R0) (N:=u 4) bp
  have upName:EffDigitName W (j.map (u 0)) (j.map R0) (j.map (u 3)) (j.map (u 4)) (j.map Q0) (j.map (u 3)) (v 27):=
    ⟨eqQ.symm ▸ nt,eqQ.symm ▸ rows'⟩
  have te:=eff_digit_name_image W Z j typed0 np nm upName
  have v27:N.mem (v 27) V:=(s.range _).mpr ⟨τ0,te⟩
  let t:Fin 11→M.Domain:=fun i=>[u 0,u 1,u 2,R0,u 7,u 8,u 9,u 10,u 11,u 12,u 13].get i
  obtain ⟨p,p0⟩:=rt_tuple_exists_l K t
  have eq:(fun i=>j.map (t i))=(fun i:Fin 11=>[v 0,v 1,v 2,R,v 7,v 8,v 9,v 10,v 11,v 12,v 13].get i):=by
    funext i
    refine Fin.cases ?_ ?_ i
    · exact ue 0
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ue 1
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact ue 2
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact Re
          · intro i
            refine Fin.cases ?_ ?_ i
            · exact ue 7
            · intro i
              refine Fin.cases ?_ ?_ i
              · exact ue 8
              · intro i
                refine Fin.cases ?_ ?_ i
                · exact ue 9
                · intro i
                  refine Fin.cases ?_ ?_ i
                  · exact ue 10
                  · intro i
                    refine Fin.cases ?_ ?_ i
                    · exact ue 11
                    · intro i
                      refine Fin.cases ?_ ?_ i
                      · exact ue 12
                      · intro i
                        refine Fin.cases ?_ ?_ i
                        · exact ue 13
                        · intro i;exact i.elim0
  have ep:j.map p=v 28:=rt_tuple_unique_l W.1 (eq ▸ zhu_trace_tuple_image j p0) pk
  have v28:N.mem (v 28) V:=(s.range _).mpr ⟨p,ep⟩
  have v29:N.mem (v 29) V:=v_subset_mem_l J s.rank rv least.1.2.1.1
  refine ⟨rv,fun i=>?_⟩
  by_cases h:i.val<25
  · exact first25 i h
  · have cs:i=25∨i=26∨i=27∨i=28∨i=29:=by omega
    rcases cs with rfl|rfl|rfl|rfl|rfl
    · exact v25
    · exact v26
    · exact v27
    · exact v28
    · exact v29

#print axioms zhu_gtg_uniform_source_slots
end UltimateL.RouteCol
