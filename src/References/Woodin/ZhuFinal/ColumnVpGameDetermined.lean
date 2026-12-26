import ColumnVpIndexBack
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem vp_seven_tags {w : M.Domain} (hw : M.IsOmega w) :
    ∃ a b c d e f g : M.Domain,
      (∀ t,List.Mem t [a,b,c,d,e,f,g] → M.mem t w) ∧ [a,b,c,d,e,f,g].Nodup ∧ M.mem a w ∧ M.mem b w ∧ b≠a := by
  obtain ⟨a,ae,aw⟩ := hw.1.1
  obtain ⟨b,sb,bw⟩ := hw.1.2 a aw
  obtain ⟨c,sc,cw⟩ := hw.1.2 b bw
  obtain ⟨d,sd,dw⟩ := hw.1.2 c cw
  obtain ⟨e,se,ew⟩ := hw.1.2 d dw
  obtain ⟨f,sf,fw⟩ := hw.1.2 e ew
  obtain ⟨g,sg,gw⟩ := hw.1.2 f fw
  have mab : M.mem a b := sb.predecessor_mem
  have nab : a≠b := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl a aw (eq.symm ▸ mab)
  have mac : M.mem a c := ((hw.isOrdinal K).mem cw).transitive b sc.predecessor_mem a mab
  have nac : a≠c := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl a aw (eq.symm ▸ mac)
  have mad : M.mem a d := ((hw.isOrdinal K).mem dw).transitive c sd.predecessor_mem a mac
  have nad : a≠d := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl a aw (eq.symm ▸ mad)
  have mae : M.mem a e := ((hw.isOrdinal K).mem ew).transitive d se.predecessor_mem a mad
  have nae : a≠e := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl a aw (eq.symm ▸ mae)
  have maf : M.mem a f := ((hw.isOrdinal K).mem fw).transitive e sf.predecessor_mem a mae
  have naf : a≠f := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl a aw (eq.symm ▸ maf)
  have mag : M.mem a g := ((hw.isOrdinal K).mem gw).transitive f sg.predecessor_mem a maf
  have nag : a≠g := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl a aw (eq.symm ▸ mag)
  have mbc : M.mem b c := sc.predecessor_mem
  have nbc : b≠c := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl b bw (eq.symm ▸ mbc)
  have mbd : M.mem b d := ((hw.isOrdinal K).mem dw).transitive c sd.predecessor_mem b mbc
  have nbd : b≠d := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl b bw (eq.symm ▸ mbd)
  have mbe : M.mem b e := ((hw.isOrdinal K).mem ew).transitive d se.predecessor_mem b mbd
  have nbe : b≠e := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl b bw (eq.symm ▸ mbe)
  have mbf : M.mem b f := ((hw.isOrdinal K).mem fw).transitive e sf.predecessor_mem b mbe
  have nbf : b≠f := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl b bw (eq.symm ▸ mbf)
  have mbg : M.mem b g := ((hw.isOrdinal K).mem gw).transitive f sg.predecessor_mem b mbf
  have nbg : b≠g := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl b bw (eq.symm ▸ mbg)
  have mcd : M.mem c d := sd.predecessor_mem
  have ncd : c≠d := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl c cw (eq.symm ▸ mcd)
  have mce : M.mem c e := ((hw.isOrdinal K).mem ew).transitive d se.predecessor_mem c mcd
  have nce : c≠e := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl c cw (eq.symm ▸ mce)
  have mcf : M.mem c f := ((hw.isOrdinal K).mem fw).transitive e sf.predecessor_mem c mce
  have ncf : c≠f := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl c cw (eq.symm ▸ mcf)
  have mcg : M.mem c g := ((hw.isOrdinal K).mem gw).transitive f sg.predecessor_mem c mcf
  have ncg : c≠g := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl c cw (eq.symm ▸ mcg)
  have mde : M.mem d e := se.predecessor_mem
  have nde : d≠e := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl d dw (eq.symm ▸ mde)
  have mdf : M.mem d f := ((hw.isOrdinal K).mem fw).transitive e sf.predecessor_mem d mde
  have ndf : d≠f := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl d dw (eq.symm ▸ mdf)
  have mdg : M.mem d g := ((hw.isOrdinal K).mem gw).transitive f sg.predecessor_mem d mdf
  have ndg : d≠g := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl d dw (eq.symm ▸ mdg)
  have mef : M.mem e f := sf.predecessor_mem
  have nef : e≠f := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl e ew (eq.symm ▸ mef)
  have meg : M.mem e g := ((hw.isOrdinal K).mem gw).transitive f sg.predecessor_mem e mef
  have neg : e≠g := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl e ew (eq.symm ▸ meg)
  have mfg : M.mem f g := sg.predecessor_mem
  have nfg : f≠g := fun eq=>(hw.isOrdinal K).wellOrder.linear.irrefl f fw (eq.symm ▸ mfg)
  refine ⟨a,b,c,d,e,f,g,?_,?_,aw,bw,nab.symm⟩
  · intro t h
    rcases List.mem_cons.mp h with rfl|h
    · exact aw
    · rcases List.mem_cons.mp h with rfl|h
      · exact bw
      · rcases List.mem_cons.mp h with rfl|h
        · exact cw
        · rcases List.mem_cons.mp h with rfl|h
          · exact dw
          · rcases List.mem_cons.mp h with rfl|h
            · exact ew
            · rcases List.mem_cons.mp h with rfl|h
              · exact fw
              · rcases List.mem_cons.mp h with rfl|h
                · exact gw
                · cases h
  · simp [List.nodup_cons,nab,nac,nad,nae,naf,nag,nbc,nbd,nbe,nbf,nbg,ncd,nce,ncf,ncg,nde,ndf,ndg,nef,neg,nfg]

include Z in
theorem vp_game_determined {w R Q F C B L z E T A : M.Domain}
    (real : Baire_d J w R) (fs : Fseq_space_d J w Q F)
    (det : OrdinalPullbackDetAt Z w Q R)
    (digits : ∀ p k,Rd_entry_d p k T → ∃ j,M.mem j w ∧ ∃ n,M.mem n w ∧ KPair_d M k j n) :
    ∃ b : Bool,∃ σ,OrdWinner Z b w Q F σ (VpPlayGood (M:=M) w R A C B L z E T) := by
  obtain ⟨tc,tb,tz,teq,tl,te,tt,tags,nd,ow,uw,diff⟩ := vp_seven_tags Z real.1
  obtain ⟨U,runs⟩ := ZF.exists_functionSpace Z J w Q
  obtain ⟨π,pf,cont,audit⟩ := vp_audit_map Z real ow uw runs
    (C:=C) (B:=B) (L:=L) (z:=z) (E:=E) (T:=T)
    (tc:=tc) (tb:=tb) (tz:=tz) (teq:=teq) (tl:=tl) (te:=te) (tt:=tt)
  obtainₛ D,dr := ⟪c ∈ R | VpIndexedGood(w,R,A,tc,tb,tz,tl,te,tt,tb,c)⟫
  have pay p (fn : Fn0_d w Q p) :
      PullPay π D p ↔ VpPlayGood (M:=M) w R A C B L z E T p := by
    have f := fn0_function_l K fn
    obtain ⟨c,cr,pc⟩ := pf.2.2 p ((runs p).mpr f)
    have mat := vp_matches Z real.1 uw diff f (audit p c pc) tags nd
    obtain ⟨P,pr⟩ := vp_play_range_exists Z f
    have h := (vp_indexed_good_iff Z real f digits mat pr (A:=A)).trans (vp_play_good_range Z pr (R:=R) (A:=A) (C:=C) (B:=B) (L:=L) (z:=z) (E:=E) (T:=T)).symm
    exact ⟨fun ⟨d,dd,pd⟩=>by
      have eq : d=c := pf.1.2 _ _ _ pd pc
      exact h.mp ((dr c).mp (eq ▸ dd)).2,
      fun good=>⟨c,(dr c).mpr ⟨cr,h.mpr good⟩,pc⟩⟩
  obtain ⟨b,σ,win⟩ := det D (fun c h=>((dr c).mp h).1) U runs F fs π (fn0_of_function_l K pf) cont
  refine ⟨b,σ,win.1,?_⟩
  intro p fn follow
  have h := win.2 p fn follow
  cases b
  · exact fun good=>h ((pay p fn).mpr good)
  · exact (pay p fn).mp h
#print axioms vp_game_determined
end UltimateL.RouteCol
