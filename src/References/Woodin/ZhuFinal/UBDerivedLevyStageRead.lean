import UBDerivedLevyStandard
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (CW : W.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CW
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 7000000

include CW in
theorem vp_stage_index {ω A A₀ T U i m n κ δ ξ:W.Domain}
    (hw:W.IsOmega ω) (af:W.IsSetFunctionFromTo J A ω A₀)
    (ord:∀ i κ,Entry_d W i κ A→W.IsOrdinal κ)
    (inc:∀ i j κ δ,W.mem i j→Entry_d W i κ A→Entry_d W j δ A→W.mem κ δ)
    (tf:W.IsSetFunctionFromTo J T ω U)
    (rows:∀ i t,Entry_d W i t T→VpLevyTableRow J ω A i t)
    (mw:W.mem m ω) (succ:W.SuccessorOf n m)
    (ik:Entry_d W m κ A) (suc:W.SuccessorOf δ κ)
    (idx:VpLevyIndex T i ξ) :
    W.mem ξ δ↔W.mem i n := by
  obtain ⟨D,B,L,b,F,R,Γ,dec,ξD⟩ := idx
  have iw : W.mem i ω := by
    obtain ⟨t,a₁,a₂,a₃,a₄,a₅,it,h₀,h₁,h₂,h₃,h₄,h₅⟩ := dec
    exact tf.input_mem_of_pairMember it
  obtain ⟨α,D',B',L',b',F',R',Γ',iα,dec',hD,block,bB,top,O,fs,order,OF,map⟩ :=
    vp_levy_decode_at CW tf rows iw
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW tf.1 dec dec'
  have le := ((hD ξ).mp ξD).1
  have ant := ((hD ξ).mp ξD).2
  constructor
  · intro ξδ
    rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem iw) ((hw.isOrdinal K).mem mw) with eq|lt|gt
    · exact (succ i).mpr (.inr (eq ▸ fun _=>Iff.rfl))
    · exact (succ i).mpr (.inl lt)
    · have κξ := ant m gt κ ik
      rcases (suc ξ).mp ξδ with h|eq
      · exact (KP.mem_irrefl_d K κ ((ord m κ ik).transitive ξ h κ κξ)).elim
      · exact (KP.mem_irrefl_d K κ ((Z.1.eq_of_same_members ξ κ eq) ▸ κξ)).elim
  · intro iN
    rcases (succ i).mp iN with im|eq
    · have ακ := inc i m α κ im iα ik
      exact (suc ξ).mpr (.inl (le.elim ((ord m κ ik).transitive α ακ ξ) (fun e=>e ▸ ακ)))
    · obtain rfl := Z.1.eq_of_same_members i m eq
      obtain rfl := af.1.2 i α κ iα ik
      exact (suc ξ).mpr (le.elim Or.inl (fun e=>.inr (e ▸ fun _=>Iff.rfl)))

/-- Exact membership read through all three original maps: no
choice of different coordinate representatives, no new rows. -/
set_predicate VpStandardEdge / vp_standard_edge_m (T p a) in W :=
  ⟪∃ i c d D B L b F R Γ ξ s n u y,
    entry_sat_l(i,c,p)∧VpLevyDecode(T,i,D,B,L,b,F,R,Γ)∧ξ∈D∧
    entry_sat_l(c,d,Γ)∧entry_sat_l(ξ,s,d)∧entry_sat_l(n,y,s)∧KPair_d(u,ξ,n)∧KPair_d(a,u,y)⟫

include CW in
theorem vp_standard_edge_read {ω A P R lam T U Q S B L X P' R' G F E H p q:W.Domain}
    (hw:W.IsOmega ω) (prod:Fp_product_d Z ω A P R)
    (comp:VpStandardComparison CW ω A P R lam T U Q S B L X P' R' G F E H)
    (pq:Entry_d W p q H) :
    ∀ a,W.mem a q↔VpStandardEdge T p a := by
  obtain ⟨v,w,pv,vw,wq⟩ := (comp.read p q).mp pq
  obtain ⟨pP,vQ,g⟩ := (comp.read1 p v).mp pv
  obtain ⟨_,wB,f⟩ := (comp.read2 v w).mp vw
  obtain ⟨_,qP,h⟩ := (comp.read3 w q).mp wq
  obtain ⟨n,nw,pa⟩ := (prod.conditions p).mp pP
  obtain ⟨m,mw,vf,vd,vr⟩ := (comp.outer.conditions v).mp vQ
  intro a
  constructor
  · intro aq
    obtain ⟨ξ,j,s,u,y,au,pu,ξs,sy⟩ := (h a).mp aq
    obtain ⟨i,d,id,sd⟩ := (vp_flatten_entry CW f).mp ξs
    obtain ⟨c,D,B',L',b,F',R'',Γ,ic,dec,cd⟩ := g.2 i d id
    obtain ⟨κ,D',B'',L'',b',F'',R''',Γ',iw,ik,dec',block,dB⟩ :=
      vp_outer_row_read CW hw comp.table comp.rows comp.outer vQ id
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW comp.table.1 dec dec'
    exact ⟨i,c,d,D,B',L',b,F',R'',Γ,ξ,s,j,u,y,ic,dec,(((block.members d).mp dB).2.2.2 ξ s sd).1,cd,sd,sy,pu,au⟩
  · rintro ⟨i,c,d,D,B',L',b,F',R'',Γ,ξ,s,j,u,y,ic,dec,ξD,cd,sd,sy,pu,au⟩
    obtain ⟨d',id',cd'⟩ := vp_outer_graph_source CW comp.table.1 pa.function g dec ic
    obtain ⟨κ,D',B'',L'',b',F'',R''',Γ',ik,dec',hD,block,bB,top,O,fs,order,OF,map⟩ :=
      vp_levy_decode_at CW comp.table comp.rows (hw.transitive K n nw i ((pa.domain i).mpr ⟨c,ic⟩))
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := vp_levy_decode_unique CW comp.table.1 dec dec'
    obtain rfl := map.functional c d d' cd cd'
    exact (h a).mpr ⟨ξ,j,s,u,y,au,pu,(vp_flatten_entry CW f).mpr ⟨i,d,id',sd⟩,sy⟩

#print axioms vp_stage_index
#print axioms vp_standard_edge_read
end UltimateL.HODSeat.RelativeDegree.Vopenka
