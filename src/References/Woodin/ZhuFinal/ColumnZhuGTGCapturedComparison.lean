import ColumnZhuGTGOriginalWindow
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M:Structure.{0}}(CM:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

structure ZhuGTGCapturedComparison {w η C A D η0 P R L H:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(high:ZhuHighRankPair CM S D)
    (B:ZhuCommonHighBackground CM high.old w η0 P R L H)
    {dn:Nonempty {x // M.mem x D}}{DZ:(rt_model_l D dn).Models ZF}
    (orig:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ) where
  oldDeck:(ZhuBgModel CM B.B).Domain
  movedDeck:(rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩).Domain
  oldOuter:(ZhuBgModel CM B.B).Domain
  movedOuter:(rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩).Domain
  oldPair:KPair_d (ZhuBgModel CM B.B) oldOuter ⟨η0,B.aD⟩ oldDeck
  movedPair:Rd_entry_d (orig.s 8).val movedOuter.val S.FU
  oldDeckRead:Rd_entry_d (orig.s 0).val oldDeck.val S.F0
  movedDeckRead:Rd_entry_d (orig.s 0).val movedDeck.val S.FU
  oldOuterRead:Rd_entry_d (orig.s 8).val oldOuter.val S.F0
  e:FullMap (ZhuBgModel CM B.B) (ZhuBgExt CM B.B)
  ground:∀a,Gval_d (ZhuBgModel CM B.B) ⟨P,B.B.qD⟩ ⟨R,B.B.rD⟩ ⟨P,B.B.qD⟩
    (fun p=>M.mem p.val H) a (e.map a)
  rs:M.mem (B.B.e B.value) high.moved
  sameSign:∀u:(ZhuBgExt CM B.B).Domain,∀v:(rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩).Domain,
    B.B.e u=v.val→
      (Formula.satisfies (⟨fun i=>[B.value,e.map oldDeck,u].get i,fun _=>B.value⟩:
          Env (ZhuBgExt CM B.B) 3) zhuStableInnerFormula↔
        Formula.satisfies (⟨fun i=>[⟨B.B.e B.value,rs⟩,movedDeck,v].get i,fun _=>movedDeck⟩:
          Env (rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩) 3) zhuStableInnerFormula)

theorem zhu_gtg_captured_comparison {w η C A D η0 P R L H P_low:M.Domain}{Φ:List Lr_formula}
    (S:ZhuFiniteAdequateCapture CM w η C A Φ)(hw:M.IsOmega w)
    (dt:M.TransitiveSet D)(high:ZhuHighRankPair CM S D)
    (B:ZhuCommonHighBackground CM high.old w η0 P R L H)
    {dn:Nonempty {x // M.mem x D}}{DZ:(rt_model_l D dn).Models ZF}
    (orig:ZhuGTGOriginalWindow (w:=w) (η:=η) dn DZ)
    (ax:∀i,M.mem (orig.a i).val S.X)(sx:∀i,M.mem (orig.s i).val S.X)
    (lowtr:M.TransitiveSet P_low)(lowct:M.CardinalLessOrEqual I P_low w)(lowX:M.mem P_low S.X)
    (low:∀i:Fin 18,i.val<9∨14≤i.val→M.mem (orig.a i).val P_low)
    (aedge:Rd_entry_d η η0 S.F0)
    (rs:M.mem (B.B.e B.value) high.moved)
    (br:Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l high.movedZF))) ⟨w,high.movedw⟩ ⟨B.B.e B.value,rs⟩)
    (cnt:∃f:Nat→M.Domain,Function.Surjective f):
    Nonempty (ZhuGTGCapturedComparison CM S high B orig):=by
  let N0:=ZhuBgModel CM B.B
  let Z0:=ZhuBgZF CM B.B
  let N1:=rt_model_l high.moved ⟨⟨w,high.movedw⟩⟩
  let Z1:=ZFC.models_zf_l high.movedZF
  let E:=ZhuBgExt CM B.B
  let G:=fun p:N0.Domain=>M.mem p.val H
  let q:N0.Domain:=⟨P,B.B.qD⟩
  let r:N0.Domain:=⟨R,B.B.rD⟩
  have gen:=((B.B.source.generic_code_l I Z.1 B.B.transitive (ZF.modelsKP Z0) q r q H).mp B.B.gset).2
  let ZE:=preserves_zf_l B.B.order Z0 gen
  let i:FullMap E M:=⟨B.B.e,B.B.inj,B.B.full⟩
  let j:FullMap N1 M:=⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a z=>⟨fun hz=>⟨⟨z,high.movedtr a.val a.property z hz⟩,hz,rfl⟩,by rintro ⟨a,h,rfl⟩;exact h⟩⟩
  obtain ⟨a0,a1,ar0,ar1⟩:=zhu_gtg_capture_fields CM S high B.B (fun k=>(orig.a k).val) (fun k=>(orig.a k).property) ax
  obtain ⟨s0,s1,sr0,sr1⟩:=zhu_gtg_capture_fields CM S high B.B (fun k=>(orig.s k).val) (fun k=>(orig.s k).property) sx
  have wl:Rd_entry_d w w S.F0:=by
    simpa only [orig.wEq] using (zhu_gtg_counted_pin CM S hw lowtr lowct lowX (low 0 (.inl (by decide)))).1
  obtain ⟨dp0,dp1⟩:=zhu_gtg_captured_tuple CM S hw dt high B.B dn DZ orig.deck ar0 (sr0 0) ar1 (sr1 0)
  obtain ⟨sp0,_⟩:=zhu_gtg_captured_tuple CM S hw dt high B.B dn DZ orig.packet
    (fun k=>sr0 ⟨k.val,by omega⟩) (sr0 7) (fun k=>sr1 ⟨k.val,by omega⟩) (sr1 7)
  have op:Rt_tuple_d (fun k:Fin 2=>[⟨η,orig.ao⟩,orig.s 0].get k) (orig.s 8):=⟨orig.s 0,orig.outer,rfl⟩
  have ηX:M.mem η S.X:=(S.F0iso.function.bound_l aedge).1
  obtain ⟨η1,_,ηe⟩:=S.FUiso.function.2.1 η (S.XE _ ηX)
  have ηm:M.mem η1 high.moved:=(S.FUiso.member η D η1 high.moved ηe high.movedEdge).mp orig.ao
  obtain ⟨op0,_⟩:=zhu_gtg_captured_tuple CM S hw dt high B.B dn DZ op
    (b:=fun k:Fin 2=>[⟨η0,B.aD⟩,s0 0].get k) (b0:=s0 8)
    (c:=fun k:Fin 2=>[⟨η1,ηm⟩,s1 0].get k) (c0:=s1 8)
    (Fin.cases aedge (Fin.cases (sr0 0) (fun k=>k.elim0))) (sr0 8)
    (Fin.cases ηe (Fin.cases (sr1 0) (fun k=>k.elim0))) (sr1 8)
  have oldPair:KPair_d N0 (s0 8) ⟨η0,B.aD⟩ (s0 0):=by
    obtain ⟨t,pp,eq⟩:=op0
    have eq0:t=s0 0:=eq
    exact eq0 ▸ pp
  obtain ⟨e,eg,truth⟩:=zhu_gtg_captured_top CM S hw dt high B dn DZ orig.wo orig.ao wl aedge (sr0 7) orig.top
  obtain ⟨v,read⟩:=(zhuGTGSourceInner_read ZE _).mp truth
  have pp0:=zhu_trace_tuple_image e sp0
  have dpE:=zhu_trace_tuple_image e dp0
  have eS:(fun k:Fin 7=>[v 24,v 18,v 19,v 20,v 21,v 22,v 23].get k)=
      (fun k:Fin 7=>e.map (s0 ⟨k.val,by omega⟩)):=rt_tuple_inj_l read.2.1 pp0
  have dEq:v 24=e.map (s0 0):=congrFun eS 0
  have aEq:(fun k:Fin 18=>v ⟨k.val,by omega⟩)=fun k=>e.map (a0 k):=
    rt_tuple_inj_l (dEq ▸ read.1) dpE
  have wEq:v 0=e.map ⟨w,B.wD⟩:=by
    have eq:(a0 0).val=w:=by
      have w0:Rd_entry_d (orig.a 0).val w S.F0:=orig.wEq.symm ▸ wl
      exact S.F0iso.function.2.2 _ ((S.F0iso.function.bound_l (ar0 0)).1) _ ((S.F0iso.function.bound_l (ar0 0)).2) _ ((S.F0iso.function.bound_l w0).2) (ar0 0) w0
    exact (congrFun aEq 0).trans (congrArg e.map (Subtype.ext eq))
  have zEq:v 19=e.map (s0 2):=congrFun eS 2
  obtain ⟨Rval,Rq,Rread⟩:=B.name.value_l Z0 B.omega B.heights B.product gen
  have eqR:Rval=B.value:=qval_unique_l Rq B.evaluated
  have rr u:E.mem u B.value↔Rp_value_d Z0 ⟨w,B.wD⟩ ⟨η0,B.aD⟩ q r G u:=eqR▸Rread u
  have join:∀a b,E.mem a B.value→E.mem b B.value→∃u,E.mem u B.value∧RelLe (v 19) a u∧RelLe (v 19) b u:=by
    intro a b am bm
    obtain ⟨u,ur,ua,ub⟩:=zhu_Rp_relative_join Z0 B.omega B.heights B.product gen e.map eg (z:=s0 2)
      ((rr a).mp am) ((rr b).mp bm)
    exact ⟨u,(rr u).mpr ur,zEq.symm▸ua,zEq.symm▸ub⟩
  have closure:∀u U a,E.mem u B.value→Seed (M:=E) (v 19) u U→La_d U a→Fn0_d (v 0) (v 0) a→E.mem a B.value:=by
    intro u U a um seed la fn
    exact (rr a).mpr (zhu_Rp_relative_closed Z0 B.omega B.heights B.product gen e.map eg
      ((rr u).mp um) (zEq▸seed) la (wEq▸fn))
  obtain ⟨d,dw,dU,dz,dL,dP,dQ,dC,dF,dT,dNP,done,dcr,dcd,dH,dh,dR,dq,dl,dtau,dpacket,db,dp,dx,df,dg,pack,pins,least,earlier,src,tr⟩:=
    zhu_gtg_source_deck ZE read join closure
  have cCert:ZhuGTGCertLaw Z1 (s1 1) (a1 0) (s1 2) (s1 3) (s1 4) (s1 5)
      (a1 9) (a1 10) (a1 11) (a1 7) (a1 8) (a1 12) (a1 13):=by
    let ρ:Env (rt_model_l D dn) 13:=⟨fun k=>[orig.s 1,orig.a 0,orig.s 2,orig.s 3,orig.s 4,orig.s 5,
      orig.a 9,orig.a 10,orig.a 11,orig.a 7,orig.a 8,orig.a 12,orig.a 13].get k,fun _=>orig.s 0⟩
    let τ:Env N1 13:=⟨fun k=>[s1 1,a1 0,s1 2,s1 3,s1 4,s1 5,a1 9,a1 10,a1 11,a1 7,a1 8,a1 12,a1 13].get k,fun _=>s1 0⟩
    have pr:∀k,Rd_entry_d (ρ.bound k).val (τ.bound k).val S.FU:=
      Fin.cases (sr1 1) (Fin.cases (ar1 0) (Fin.cases (sr1 2) (Fin.cases (sr1 3) (Fin.cases (sr1 4)
        (Fin.cases (sr1 5) (Fin.cases (ar1 9) (Fin.cases (ar1 10) (Fin.cases (ar1 11) (Fin.cases (ar1 7)
        (Fin.cases (ar1 8) (Fin.cases (ar1 12) (Fin.cases (ar1 13) (fun k=>k.elim0))))))))))))) 
    exact (zhuGTGCertFormula_read Z1 τ).mp ((high.moved_query CM S hw dt zhuGTGCertFormula zhuGTGCertFormula_closed dn ρ τ pr).mp
      ((zhuGTGCertFormula_read DZ ρ).mpr orig.cert))
  obtain ⟨mp,mpRead⟩:=zhu_evaluated_map CM S
  have oldA (k:Fin 18):i.map (v ⟨k.val,by omega⟩)= (a0 k).val :=by rw [congrFun aEq k]; exact B.B.checks _ _ (eg _)
  have oldS (k:Fin 7):i.map ([v 24,v 18,v 19,v 20,v 21,v 22,v 23].get k)= (s0 ⟨k.val,by omega⟩).val:=by rw [congrFun eS k]; exact B.B.checks _ _ (eg _)
  have lowEq (k:Fin 18) (kk:k.val<9∨14≤k.val):j.map (a1 k)=i.map (v ⟨k.val,by omega⟩):=by
    have ⟨e0,e1⟩:=zhu_gtg_counted_pin CM S hw lowtr lowct lowX (low k kk)
    have h0:(a0 k).val=(orig.a k).val:=S.F0iso.function.2.2 _ (ax k) _ (S.F0iso.function.bound_l (ar0 k)).2 _ (S.F0iso.function.bound_l e0).2 (ar0 k) e0
    have h1:(a1 k).val=(orig.a k).val:=S.FUiso.function.2.2 _ (S.XE _ (ax k)) _ (S.FUiso.function.bound_l (ar1 k)).2 _ (S.FUiso.function.bound_l e1).2 (ar1 k) e1
    exact h1.trans (h0.symm.trans (oldA k).symm)
  have w0:i.map d.w=w:=by rw [dw,wEq];exact B.B.checks _ _ (eg _)
  have w1:j.map (a1 0)=w:=(lowEq 0 (.inl (by decide))).trans (dw▸w0)
  have we:a1 0=(⟨w,high.movedw⟩:N1.Domain):=Subtype.ext w1
  let R1:N1.Domain:=⟨B.B.e B.value,rs⟩
  have typed1:∀r,N1.mem r R1→N1.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z1)) r (a1 0) (a1 0):=by
    intro r rm;rw [we];exact (br.2 r).mp rm
  have np1:Npair_d (kp_pair_l (ZF.modelsKP Z1)) (a1 0) (a1 4):=by
    apply vp_npair_reflect Z1 Z j
    rw [lowEq 0 (.inl (by decide)),lowEq 4 (.inl (by decide))]
    exact dw ▸ vp_npair_image Z ZE i src.np
  have βord:E.IsOrdinal (v 23):=least.1.1
  obtain ⟨β1,βe,βm,_,βct⟩:=zhu_gtg_ordinal_case CM S hw dt high B (v 23) βord
  let β':N1.Domain:=⟨β1,βm⟩
  have lrow:Rd_entry_d (i.map d.cert.lam) (j.map (s1 3)) mp:=by
    rw [dL,show i.map (v 20)=(s0 3).val from oldS 3]
    exact (mpRead.read _ _).mpr ⟨_,sr0 3,sr1 3⟩
  have prow:Rd_entry_d (i.map d.cert.P) (j.map (s1 4)) mp:=by
    rw [dP,show i.map (v 21)=(s0 4).val from oldS 4]
    exact (mpRead.read _ _).mpr ⟨_,sr0 4,sr1 4⟩
  have qrow:Rd_entry_d (i.map d.cert.Q) (j.map (s1 5)) mp:=by
    rw [dQ,show i.map (v 22)=(s0 5).val from oldS 5]
    exact (mpRead.read _ _).mpr ⟨_,sr0 5,sr1 5⟩
  have crow:Rd_entry_d (i.map d.cert.C) (j.map (a1 9)) mp:=by
    rw [dC,show i.map (v 9)=(a0 9).val from oldA 9]
    exact (mpRead.read _ _).mpr ⟨_,ar0 9,ar1 9⟩
  have trow:Rd_entry_d (i.map d.cert.T) (j.map (a1 11)) mp:=by
    rw [dT,show i.map (v 11)=(a0 11).val from oldA 11]
    exact (mpRead.read _ _).mpr ⟨_,ar0 11,ar1 11⟩
  have eqR1:j.map R1=i.map d.tr.R:=by rw [dR];rfl
  have eqH:j.map (a1 1)=i.map d.tr.H:=by rw [dH];exact lowEq 1 (.inl (by decide))
  have eqh:j.map (a1 2)=i.map d.tr.h:=by rw [dh];exact lowEq 2 (.inl (by decide))
  have eqb:j.map (a1 3)=i.map d.b:=by rw [db];exact lowEq 3 (.inl (by decide))
  have eqNP:j.map (a1 7)=i.map d.cert.NP:=by rw [dNP];exact lowEq 7 (.inl (by decide))
  have eqone:j.map (a1 8)=i.map d.cert.one:=by rw [done];exact lowEq 8 (.inl (by decide))
  have eqp:j.map (a1 14)=i.map d.p:=by rw [dp];exact lowEq 14 (.inr (by decide))
  have eqx:j.map (a1 15)=i.map d.x:=by rw [dx];exact lowEq 15 (.inr (by decide))
  have eqf:j.map (a1 16)=i.map d.f:=by rw [df];exact lowEq 16 (.inr (by decide))
  have eqg:j.map (a1 17)=i.map d.g:=by rw [dg];exact lowEq 17 (.inr (by decide))
  have sigLaw:∀(u:E.Domain)(y:N1.Domain),i.map u=j.map y→
      (Formula.satisfies (⟨fun k=>[d.tr.R,v 24,u].get k,fun _=>B.value⟩:Env E 3) zhuStableInnerFormula ↔
      Formula.satisfies (⟨fun k=>[R1,s1 0,y].get k,fun _=>s1 0⟩:Env N1 3) zhuStableInnerFormula):=by
    intro u y uy
    exact @zhu_gtg_target_sign E N1 M ZE Z1 CM w η C A mp Φ S mpRead hw i j d
      (fun k:Fin 18=>v ⟨k.val,by omega⟩) a1 (v 24) u B.value (s1 0) y (s1 0)
      pack dp1 pins d.z (v 4) (v 5) (v 6) src tr
      (s1 1) (s1 2) (s1 3) (s1 4) (s1 5) R1 cCert typed1 np1 w0 w1
      eqR1 eqH eqh eqb (lowEq 4 (.inl (by decide))) (lowEq 5 (.inl (by decide))) (lowEq 6 (.inl (by decide)))
      eqNP eqone eqp eqx eqf eqg lrow prow qrow crow trow (v 23) (v 29) β' βe βct cnt earlier least uy
  rw [dR,dEq] at sigLaw
  exact ⟨⟨s0 0,s1 0,s0 8,s1 8,oldPair,sr1 8,sr0 0,sr1 0,sr0 8,e,eg,rs,sigLaw⟩⟩

#print axioms zhu_gtg_captured_comparison
end UltimateL.RouteCol
