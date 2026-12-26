import ColumnZhuOriginalWindowPack
import UBEffectiveQFrameCapture
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(j:FullMap M N)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "KN" => ZF.modelsKP W
set_option maxHeartbeats 10000000
set_option maxRecDepth 7000

/-- Actual rank-source data, all slots native and shared by the SAME
upper stable minimum and earlier-force. -/
structure ZhuRankSourceData (v:Fin 30→M.Domain)(R source:M.Domain) where
  d:ZhuGTGGroundDeck M Z
  wEq:d.w=v 0
  rEq:d.tr.R=R
  dataEq:zhuGTGDeckFields Z d (v 4) (v 5) (v 6)=(fun i:Fin 18=>v ⟨i.val,by omega⟩)
  posetEq:d.P=v 25∧d.L=v 26∧d.τ=v 27∧d.p=v 14∧d.b=v 3∧d.tr.packet=v 28
  certEq:d.U=v 18∧d.z=v 19∧d.cert.lam=v 20∧d.cert.P=v 21∧d.cert.Q=v 22
  cl:ZhuGTGCertLaw Z d.U d.w d.z d.cert.lam d.cert.P d.cert.Q
    d.cert.C d.cert.F d.cert.T d.cert.NP d.cert.one d.cert.cr d.cert.cd
  tl:ZhuGTGTraceLaw Z d.w d.tr.H d.tr.h d.tr.R d.b (v 4) (v 5) (v 6) d.P d.L d.τ d.p
  frame:EffQFrameLaw Z d.w d.z d.tr.H d.tr.h d.b (v 5) (v 4) (v 6)
  tests:EffQDenseTests Z d.w d.tr.R d.tr.H d.b (v 4) d.P d.L
  typed:ZhuGTGSourceReals d.w d.tr.R
  dp:Rt_tuple_d (zhuGTGDeckFields Z d (v 4) (v 5) (v 6)) (v 24)
  sp:Rt_tuple_d (fun i:Fin 7=>[v 24,d.U,d.z,d.cert.lam,d.cert.P,d.cert.Q,v 23].get i) source
  least:ZhuDeckLeast zhuCertTraceFormula (d.stable.image Z W j) (j.map (v 23)) (j.map (v 29))
  earlier:ZhuEarlierForce (j.map d.P) (j.map d.L) (j.map d.b) (j.map d.p) (j.map d.τ) (j.map d.tr.packet)

/-- Reflect only the fixed trace/frame/density laws, reconstruct the
trace packet by uniqueness, and retain the upper actual least and
earlier forces at exactly the same named p0. -/
theorem zhu_gtg_rank_source_data {v:Fin 30→M.Domain}{R source α β:M.Domain}
    (hw:M.IsOmega (v 0))
    (cl:ZhuGTGCertLaw Z (v 18) (v 0) (v 19) (v 20) (v 21) (v 22)
      (v 9) (v 10) (v 11) (v 7) (v 8) (v 12) (v 13))
    (read:ZhuGTGSourceInnerRead W (fun i=>j.map (v i)) (j.map R) (j.map source))
    (low:EffQLowPins (j.map (v 19)) (j.map (v 1)) (j.map (v 2)) (j.map α) (j.map β)):
    Nonempty (ZhuRankSourceData Z W j v R source):=by
  obtain ⟨dp,sp,_,tr,pk,least,earlier,fr,tests,typed⟩:=read
  have frame:=eff_Q_frame_law_down Z W j hw fr low
  have np:=frame.2.2.2.2.2.1
  have space:=frame.2.2.2.2.2.2.1
  have typed0:ZhuGTGSourceReals (v 0) R:=by
    refine ⟨fun x hx=>?_,?_⟩
    · exact (image_fn0_weak_iff_l K W.1 j.map j.inj j.full).mpr (typed.1 _ (j.mem.mpr hx))
    · obtain ⟨r,rr⟩:=typed.2
      obtain ⟨u,ur,_⟩:=(j.full R r).mp rr
      exact ⟨u,ur⟩
  have tr0:=zhu_gtg_trace_law_down W Z j (fun r hr=>fn0_function_l K (typed0.1 r hr)) np tr
  have tests0:EffQDenseTests Z (v 0) R (v 1) (v 3) (v 4) (v 25) (v 26):=
    (eff_Q_dense_image Z W j hw (fun r hr=>fn0_function_l K (typed0.1 r hr)) np space).mpr tests
  let a:Fin 18→M.Domain:=fun i=>v ⟨i.val,by omega⟩
  obtain ⟨d,dw,dU,dz,dL,dP,dQ,dC,dF,dT,dN,done,dcr,dcd,dH,dh,dR,dq,dv,dt,pins⟩:=
    zhu_gtg_ground_deck_read Z (a:=a) cl tr0
  have db:d.b=v 3:=pins.b
  have p0:d.p=v 14:=pins.p
  have dx:d.x=v 15:=pins.x
  have df:d.f=v 16:=pins.f
  have dg:d.g=v 17:=pins.g
  have pack:Rt_tuple_d (zhuStableTraceSlots a R) d.tr.packet:=dR ▸ pins.trace
  have pack0:Rt_tuple_d (zhuStableTraceSlots a R) (v 28):=
    zhu_gtg_tuple_reflect Z W j pk
  have ep:d.tr.packet=v 28:=rt_tuple_unique_l Z.1 pack pack0
  have data:zhuGTGDeckFields Z d (v 4) (v 5) (v 6)=a:=by
    funext i
    refine Fin.cases ?_ ?_ i
    · exact dw
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact dH
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact dh
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact db
          · intro i
            refine Fin.cases ?_ ?_ i
            · exact rfl
            · intro i
              refine Fin.cases ?_ ?_ i
              · exact rfl
              · intro i
                refine Fin.cases ?_ ?_ i
                · exact rfl
                · intro i
                  refine Fin.cases ?_ ?_ i
                  · exact dN
                  · intro i
                    refine Fin.cases ?_ ?_ i
                    · exact done
                    · intro i
                      refine Fin.cases ?_ ?_ i
                      · exact dC
                      · intro i
                        refine Fin.cases ?_ ?_ i
                        · exact dF
                        · intro i
                          refine Fin.cases ?_ ?_ i
                          · exact dT
                          · intro i
                            refine Fin.cases ?_ ?_ i
                            · exact dcr
                            · intro i
                              refine Fin.cases ?_ ?_ i
                              · exact dcd
                              · intro i
                                refine Fin.cases ?_ ?_ i
                                · exact p0
                                · intro i
                                  refine Fin.cases ?_ ?_ i
                                  · exact dx
                                  · intro i
                                    refine Fin.cases ?_ ?_ i
                                    · exact df
                                    · intro i
                                      refine Fin.cases ?_ ?_ i
                                      · exact dg
                                      · intro i
                                        exact i.elim0
  have hc:ZhuGTGCertLaw Z d.U d.w d.z d.cert.lam d.cert.P d.cert.Q
      d.cert.C d.cert.F d.cert.T d.cert.NP d.cert.one d.cert.cr d.cert.cd:=by
    simpa only [dU,dw,dz,dL,dP,dQ,dC,dF,dT,dN,done,dcr,dcd] using (show ZhuGTGCertLaw Z (v 18) (a 0) (v 19) (v 20) (v 21) (v 22) (a 9) (a 10) (a 11) (a 7) (a 8) (a 12) (a 13) from cl)
  have ht:ZhuGTGTraceLaw Z d.w d.tr.H d.tr.h d.tr.R d.b (v 4) (v 5) (v 6) d.P d.L d.τ d.p:=by
    simpa only [dw,dH,dh,dR,db,dq,dv,dt,p0] using (show ZhuGTGTraceLaw Z (a 0) (a 1) (a 2) R (v 3) (v 4) (v 5) (v 6) (v 25) (v 26) (v 27) (v 14) from tr0)
  have hf:EffQFrameLaw Z d.w d.z d.tr.H d.tr.h d.b (v 5) (v 4) (v 6):=by
    simpa only [dw,dz,dH,dh,db] using (show EffQFrameLaw Z (a 0) (v 19) (a 1) (a 2) (v 3) (v 5) (v 4) (v 6) from frame)
  have hd:EffQDenseTests Z d.w d.tr.R d.tr.H d.b (v 4) d.P d.L:=by
    simpa only [dw,dR,dH,db,dq,dv] using (show EffQDenseTests Z (a 0) R (a 1) (v 3) (v 4) (v 25) (v 26) from tests0)
  have ty:ZhuGTGSourceReals d.w d.tr.R:=by simpa only [dw,dR] using (show ZhuGTGSourceReals (a 0) R from typed0)
  have dpack:Rt_tuple_d (zhuGTGDeckFields Z d (v 4) (v 5) (v 6)) (v 24):=
    data.symm ▸ zhu_gtg_tuple_reflect Z W j dp
  have spp:Rt_tuple_d (fun i:Fin 7=>[v 24,d.U,d.z,d.cert.lam,d.cert.P,d.cert.Q,v 23].get i) source:=by
    have sp0:Rt_tuple_d (fun i:Fin 7=>j.map ([v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i)) (j.map source):=by
      have eq:(fun i:Fin 7=>j.map ([v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i))=
          (fun i:Fin 7=>[j.map (v 24),j.map (v 18),j.map (v 19),j.map (v 20),j.map (v 21),j.map (v 22),j.map (v 23)].get i):=by
        funext i
        refine Fin.cases ?_ ?_ i
        · exact rfl
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact rfl
          · intro i
            refine Fin.cases ?_ ?_ i
            · exact rfl
            · intro i
              refine Fin.cases ?_ ?_ i
              · exact rfl
              · intro i
                refine Fin.cases ?_ ?_ i
                · exact rfl
                · intro i
                  refine Fin.cases ?_ ?_ i
                  · exact rfl
                  · intro i
                    refine Fin.cases ?_ ?_ i
                    · exact rfl
                    · intro i
                      exact i.elim0
      exact eq.symm ▸ sp
    have eq:(fun i:Fin 7=>[v 24,d.U,d.z,d.cert.lam,d.cert.P,d.cert.Q,v 23].get i)=
        (fun i:Fin 7=>[v 24,v 18,v 19,v 20,v 21,v 22,v 23].get i):=by
      funext i
      refine Fin.cases ?_ ?_ i
      · exact rfl
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact dU
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact dz
          · intro i
            refine Fin.cases ?_ ?_ i
            · exact dL
            · intro i
              refine Fin.cases ?_ ?_ i
              · exact dP
              · intro i
                refine Fin.cases ?_ ?_ i
                · exact dQ
                · intro i
                  refine Fin.cases ?_ ?_ i
                  · exact rfl
                  · intro i
                    exact i.elim0
    exact eq.symm ▸ zhu_gtg_tuple_reflect Z W j sp0
  have le:ZhuDeckLeast zhuCertTraceFormula (d.stable.image Z W j) (j.map (v 23)) (j.map (v 29)):=by
    change ZhuStableLeast zhuCertTraceFormula (j.map d.P) (j.map d.L) (j.map d.b) (j.map d.p)
      (j.map d.τ) (j.map d.tr.packet) (j.map d.tr.R) (j.map d.x) (j.map d.f) (j.map d.g)
      (j.map (v 23)) (j.map (v 29))
    simpa only [dq,dv,db,p0,dt,ep,dR,dx,df,dg] using least
  have er:ZhuEarlierForce (j.map d.P) (j.map d.L) (j.map d.b) (j.map d.p) (j.map d.τ) (j.map d.tr.packet):=by
    simpa only [dq,dv,db,p0,dt,ep] using earlier
  exact ⟨⟨d,dw,dR,data,⟨dq,dv,dt,p0,db,ep⟩,⟨dU,dz,dL,dP,dQ⟩,hc,ht,hf,hd,ty,dpack,spp,le,er⟩⟩
#print axioms zhu_gtg_rank_source_data
end UltimateL.RouteCol
