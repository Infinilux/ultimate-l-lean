import ColumnZhuCheckedCertDeck
import ColumnZhuOriginalClassTrace
import ColumnZhuOriginalEffectiveCone
import ColumnZhuClassZero
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M E:Structure.{0}}(Z:M.Models ZF)(ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

include Z ZE in
/-- The actual original maximal augmented source and any true
effective positive generic give a genuine checked ground deck with
both BAD rank packs, and the exact full rank coverage needed at
that generic. The decoder comes from the fixed ground ordinal
packet, independently of the generic. -/
theorem zhu_actual_class_certificate {e:FullMap M E}
    {w R θ z H₀ h F idx L A N D b C μ P O Q V k:M.Domain}{H r RE:E.Domain}
    (eff:EffCommonAnalyticSource Z w R z H₀ h F idx L A N D b C μ P O Q V k)
    (data:ZhuDecodedGoodData Z w R θ z)
    (base:ZhuClassBase Z e w R data.base.S' D b C μ P O z H)
    (code:ZhuGroundClassCode Z w R data.base.S' D b C μ z)
    (rr:E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (rd:∀n v,Rd_entry_d (e.map n) (e.map v) r↔M.mem n w∧∃p,E.mem (e.map p) H∧∀x,M.mem x p→Rd_entry_d n v x)
    (all:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧e.map a₀=a)
    (real':Baire_d JE (e.map w) RE)(dc':Dc_d JE (e.map w)):
    ∃d:ZhuCheckedCertDeck Z w code.U z,∃T,
      Seed (M:=E) (e.map code.U) r T∧
      (∀b,La_d T b→Fn0_d (e.map w) (e.map w) b→
        ∃a,ZhuJointCertDeck.Hit ZE (d.image Z ZE e rr) b a)∧
      (∀b a,ZhuJointCertDeck.Hit ZE (d.image Z ZE e rr) b a→
        ∀a₀,E.mem a₀ a→∃b₀,ZhuJointCertDeck.Hit ZE (d.image Z ZE e rr) b₀ a₀):=by
  obtain ⟨tsec,fS,fi,T,frm,fc,fic,cv,xv,tv,seed,id,f,v,s,cons,vals,sv,decM,decE,ve⟩:=
    zhu_actual_class_deck Z ZE e data base code rr rd all
  have sw:s 0=w:=e.inj ((sv 0).trans ve)
  let orig:=data.base
  have oneNonempty:∃u,M.mem u orig.one:=Classical.byContradiction fun no=>
    orig.oneNe (Z.1.eq_of_same_members _ _ fun u=>⟨fun zu=>(eff.ze u zu).elim,fun hu=>(no ⟨u,hu⟩).elim⟩)
  have basic:ZhuBasicDeckLaw Z w orig.F orig.T orig.NP orig.one:=⟨orig.np,orig.tree,orig.oneMem,oneNonempty⟩
  let bf:Fin 5→M.Domain:=fun i=>[f 0,f 5,f 6,f 7,f 8].get i
  have bc:∀i,FactorConst R ([w,orig.F,orig.T,orig.NP,orig.one].get i) (bf i):=(Fin.cases (cons 0) (Fin.cases (cons 5) (Fin.cases (cons 6) (Fin.cases (cons 7) (Fin.cases (cons 8) (fun i=>i.elim0))))))
  have bv:∀i,ZhuClassValue Z e R orig.S' z H (bf i) ([v 0,v 5,v 6,v 7,v 8].get i):=(Fin.cases (vals 0) (Fin.cases (vals 5) (Fin.cases (vals 6) (Fin.cases (vals 7) (Fin.cases (vals 8) (fun i=>i.elim0))))))
  have law:=zhu_class_basic_deck_law Z ZE base frm all fc fic cv xv tv basic bf bc bv
  have ol:M.IsOrdinal orig.kappa:=by obtain ⟨_,_,_,_,h,_,_,_,_,_,_,_⟩:=data.deck;exact h
  have hwv:E.IsOmega (v 0):=ve.symm▸real'.1
  let ef:Fin 10→M.Domain:=fun i=>[f 0,f 1,f 2,f 3,f 4,f 7,f 8,f 8,f 6,f 5].get i
  have ec:∀i,FactorConst R ([w,orig.kappa,orig.P,orig.Q,orig.C,orig.NP,orig.one,orig.one,orig.T,orig.F].get i) (ef i):=(Fin.cases (cons 0) (Fin.cases (cons 1) (Fin.cases (cons 2) (Fin.cases (cons 3) (Fin.cases (cons 4) (Fin.cases (cons 7) (Fin.cases (cons 8) (Fin.cases (cons 8) (Fin.cases (cons 6) (Fin.cases (cons 5) (fun i=>i.elim0)))))))))))
  have ev:∀i,ZhuClassValue Z e R orig.S' z H (ef i) ([v 0,v 1,v 2,v 3,v 4,v 7,v 8,v 8,v 6,v 5].get i):=(Fin.cases (vals 0) (Fin.cases (vals 1) (Fin.cases (vals 2) (Fin.cases (vals 3) (Fin.cases (vals 4) (Fin.cases (vals 7) (Fin.cases (vals 8) (Fin.cases (vals 8) (Fin.cases (vals 6) (Fin.cases (vals 5) (fun i=>i.elim0)))))))))))
  obtain ⟨eqPack⟩:=zhu_actual_class_bad_pack Z ZE base frm all fc fic cv xv tv ol orig.np orig.frame orig.words orig.tree
    orig.allrank orig.badEq orig.badStrict ef ec ev hwv
  obtain ⟨fz,fzc,fzv⟩:=zhu_class_zero_constant Z ZE base
  let sf:Fin 10→M.Domain:=fun i=>[f 0,f 1,f 2,f 3,f 4,f 7,f 8,fz,f 6,f 5].get i
  have sc:∀i,FactorConst R ([w,orig.kappa,orig.P,orig.Q,orig.C,orig.NP,orig.one,z,orig.T,orig.F].get i) (sf i):=(Fin.cases (cons 0) (Fin.cases (cons 1) (Fin.cases (cons 2) (Fin.cases (cons 3) (Fin.cases (cons 4) (Fin.cases (cons 7) (Fin.cases (cons 8) (Fin.cases (fzc) (Fin.cases (cons 6) (Fin.cases (cons 5) (fun i=>i.elim0)))))))))))
  have sv':∀i,ZhuClassValue Z e R orig.S' z H (sf i) ([v 0,v 1,v 2,v 3,v 4,v 7,v 8,e.map z,v 6,v 5].get i):=(Fin.cases (vals 0) (Fin.cases (vals 1) (Fin.cases (vals 2) (Fin.cases (vals 3) (Fin.cases (vals 4) (Fin.cases (vals 7) (Fin.cases (vals 8) (Fin.cases (fzv) (Fin.cases (vals 6) (Fin.cases (vals 5) (fun i=>i.elim0)))))))))))
  obtain ⟨stPack⟩:=zhu_actual_class_bad_pack Z ZE base frm all fc fic cv xv tv ol orig.np orig.frame orig.words orig.tree
    orig.allrank orig.badEq orig.badStrict sf sc sv' hwv
  have dec0:ZhuDeckDecode Z code.U w (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10):=sw▸decM
  have law0:ZhuBasicDeckLaw ZE (e.map w) (e.map (s 5)) (e.map (s 6)) (e.map (s 7)) (e.map (s 8)):=by
    rw [←ve,sv 5,sv 6,sv 7,sv 8];exact law
  have eq0:ZhuBadRankPack ZE (e.map w) (e.map (s 1)) (e.map (s 2)) (e.map (s 3)) (e.map (s 4)) (e.map (s 7))
      (e.map (s 8)) (e.map (s 8)) (e.map (s 5)) (e.map (s 6)):=by
    rw [←ve,sv 1,sv 2,sv 3,sv 4,sv 7,sv 8,sv 5,sv 6];exact eqPack
  have st0:ZhuBadRankPack ZE (e.map w) (e.map (s 1)) (e.map (s 2)) (e.map (s 3)) (e.map (s 4)) (e.map (s 7))
      (e.map (s 8)) (e.map z) (e.map (s 5)) (e.map (s 6)):=by
    rw [←ve,sv 1,sv 2,sv 3,sv 4,sv 7,sv 8,sv 5,sv 6];exact stPack
  obtain ⟨d,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10⟩:=zhu_checked_cert_down Z ZE e dec0 law0 eff.ze eff.zw eq0 st0
  let q:=d.image Z ZE e rr
  have lowH:∀y,M.mem y R→RelLe z H₀ y:=by
    intro y yr
    obtain ⟨U,su⟩:=seed_exists Z z y
    exact (rel_le_seed Z su).mpr (eff.low y U yr su).1
  have cone:=zhu_actual_original_cone_large Z e orig base eff.br eff.cr lowH
  let gf:Fin 9→M.Domain:=fun i=>[f 0,f 7,f 8,f 4,f 5,f 6,f 9,f 10,fi].get i
  have gc:∀i:Fin 8,FactorConst R ([w,orig.NP,orig.one,orig.C,orig.F,orig.T,orig.cr,orig.cd].get i) (gf i.castSucc):=(Fin.cases (cons 0) (Fin.cases (cons 7) (Fin.cases (cons 8) (Fin.cases (cons 4) (Fin.cases (cons 5) (Fin.cases (cons 6) (Fin.cases (cons 9) (Fin.cases (cons 10) (fun i=>i.elim0)))))))))
  have gv:∀i,ZhuClassValue Z e R orig.S' z H (gf i) ([v 0,v 7,v 8,v 4,v 5,v 6,v 9,v 10,r].get i):=(Fin.cases (vals 0) (Fin.cases (vals 7) (Fin.cases (vals 8) (Fin.cases (vals 4) (Fin.cases (vals 5) (Fin.cases (vals 6) (Fin.cases (vals 9) (Fin.cases (vals 10) (Fin.cases (xv) (fun i=>i.elim0))))))))))
  have pins y U (yr:M.mem y R)(su:Seed (M:=M) orig.S' y U):
      La_d U w∧La_d U orig.kappa∧La_d U orig.P∧La_d U orig.Q∧La_d U orig.C∧La_d U orig.F∧La_d U orig.T∧La_d U orig.NP∧La_d U orig.one:=by
    obtain ⟨_,wh,kh,ph,qh,ch,fh,th,nh,oh,_,_⟩:=orig.pins y U yr su
    exact ⟨wh,kh,ph,qh,ch,fh,th,nh,oh⟩
  obtain ⟨seed',u,ur,cov⟩:=zhu_actual_class_order_coverage Z ZE base frm all fc fic cv xv tv orig.ordS'
    orig.source orig.frame orig.words orig.tree cone pins gf gc rfl gv
  have vLa i:La_d T (v i):=(id (v i)).mp ⟨f i,vals i⟩
  have pin:La_d T q.lam∧La_d T q.P∧La_d T q.Q:=by
    change La_d T (e.map d.lam)∧La_d T (e.map d.P)∧La_d T (e.map d.Q)
    rw [e1,e2,e3,sv 1,sv 2,sv 3]
    exact ⟨vLa 1,vLa 2,vLa 3⟩
  have ur':∀i,(u i).val=([q.w,q.NP,q.one,q.C,q.F,q.T,q.rmap,q.dmap,q.y].get i):=by
    intro i
    change (u i).val=([e.map w,e.map d.NP,e.map d.one,e.map d.C,e.map d.F,e.map d.T,e.map d.cr,e.map d.cd,r].get i)
    rw [←ve,e4,e5,e6,e7,e8,e9,e10,sv 4,sv 5,sv 6,sv 7,sv 8,sv 9,sv 10]
    exact ur i
  have out:=zhu_relative_order_outer ZE q seed' pin u ur' cov real' dc' (e.mem.mpr d.zw) (fun h=>d.ne (e.inj h))
    (zhu_bad_rank_pack_image Z ZE e d.hw d.badEq) (zhu_bad_rank_pack_image Z ZE e d.hw d.badStrict)
  exact ⟨d,T,seed,out⟩

#print axioms zhu_actual_class_certificate
end UltimateL.RouteCol
