import UBDerivedLevyFlattenFull
import UltimateL_LevyCollapse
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

set_predicate VpNativeEdge / vp_native_edge_m (q a) in W :=
  ⟪∃ ξ n s u y,KPair_d(a,u,y)∧KPair_d(u,ξ,n)∧entry_sat_l(ξ,s,q)∧entry_sat_l(n,y,s)⟫

set_predicate VpNativeRead / vp_native_read_m (q p) in W :=
  ⟪∀ a,a∈p↔VpNativeEdge(q,a)⟫

set_predicate VpRowValue / vp_row_value_m (a s) in W :=
  ⟪∃ ξ,KPair_d(a,ξ,s)⟫

set_predicate VpTaggedEdge / vp_tagged_edge_m (v a) in W :=
  ⟪∃ r t ξ s n y u,KPair_d(v,r,t)∧KPair_d(r,ξ,s)∧t∈s∧
    KPair_d(t,n,y)∧KPair_d(u,ξ,n)∧KPair_d(a,u,y)⟫

set_predicate VpFnGraphCode / vp_fn_graph_code_m (s i a) in W :=
  ⟪∃ y,KPair_d(a,i,y)∧entry_sat_l(i,y,s)⟫

include CW in
theorem vp_finite_fn_graph {ω n X s:W.Domain} (hw:W.IsOmega ω) (nw:W.mem n ω)
    (fs:W.IsSetFunctionFromTo J s n X) : Finite_d J ω s := by
  let ρ : Env W 1 := ⟨fun _=>s,fun _=>s⟩
  let φ : BinarySchema 1 := {code:=closedₛ vp_fn_graph_code_m (.bound 2) (.bound 1) .newest}
  have sat i a : φ.denote ρ i a↔VpFnGraphCode s i a := by
    simp only [φ,schema_eval]; exact vp_fn_graph_code_sat_l Z.1 _ _ _ _
  exact ZF.finite_defined_image_l J Z hw ⟨n,nw,ZF.exists_inclusionInjection Z J (fun _ h=>h)⟩ φ ρ
    (fun i inN=>by
      obtain ⟨y,yX,iy⟩ := fs.2.2 i inN
      obtain ⟨a,pair⟩ := J.total i y
      exact ⟨a,(sat i a).mpr ⟨y,pair,iy⟩⟩)
    (fun i _ a b ha hb=>by
      obtain ⟨y,pa,iy⟩ := (sat i a).mp ha
      obtain ⟨z,pb,iz⟩ := (sat i b).mp hb
      obtain rfl := fs.1.2 i y z iy iz
      exact kpair_unique_l W Z.1 pa pb)
    (fun a=>⟨fun as₀=>by
      obtain ⟨i,y,pa⟩ := fs.1.1 a as₀
      exact ⟨i,fs.input_mem_of_pairMember ⟨a,pa,as₀⟩,(sat i a).mpr ⟨y,pa,a,pa,as₀⟩⟩,
      fun ⟨i,_,h⟩=>by
        obtain ⟨y,pa,b,pb,bs⟩ := (sat i a).mp h
        exact (kpair_unique_l W Z.1 pa pb).symm ▸ bs⟩)

include CW in
theorem vp_native_read_entry {q p u y:W.Domain} (h:VpNativeRead q p) :
    Entry_d W u y p↔∃ ξ n s,KPair_d W u ξ n∧Entry_d W ξ s q∧Entry_d W n y s := by
  constructor
  · rintro ⟨a,pair,ap⟩
    obtain ⟨ξ,n,s,u',y',pa,pu,qs,sy⟩ := (h a).mp ap
    obtain ⟨rfl,rfl⟩ := kpair_injective_l W pair pa
    exact ⟨ξ,n,s,pu,qs,sy⟩
  · rintro ⟨ξ,n,s,pu,qs,sy⟩
    obtain ⟨a,pa⟩ := J.total u y
    exact ⟨a,pa,(h a).mpr ⟨ξ,n,s,u,y,pa,pu,qs,sy⟩⟩

include CW in
theorem vp_native_read_total {ω lam X P R q:W.Domain}
    (hw:W.IsOmega ω) (ol:W.IsOrdinal lam)
    (native:Levy Z ω lam X P R) (cond:VpFlatCond J ω lam q) :
    ∃ p,W.mem p P∧VpNativeRead q p := by
  obtain ⟨V,tc⟩ := ZF.tc_exists_l J Z q
  let ρ : Env W 1 := ⟨fun _=>q,fun _=>q⟩
  let φ : UnarySchema 1 := {code:=closedₛ .existsE (.conj (.mem .newest (.bound 2)) (vp_row_value_m .newest (.bound 1)))}
  have sat s : φ.denote ρ s↔∃ a,W.mem a q∧VpRowValue a s := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,vp_row_value_sat_l Z.1]; rfl
  obtain ⟨B,br⟩ := ZF.separation_exists_d Z φ ρ V
  let η : Env W 0 := ⟨Fin.elim0,fun _=>q⟩
  let ψ : BinarySchema 0 := {code:=closedₛ vp_row_value_m (.bound 1) .newest}
  have sat' a s : ψ.denote η a s↔VpRowValue a s := by
    simp only [ψ,schema_eval]; exact vp_row_value_sat_l Z.1 _ _ _
  have image s : W.mem s B↔∃ a,W.mem a q∧ψ.denote η a s := by
    refine (br s).trans ⟨fun ⟨_,h⟩=>by
      obtain ⟨a,aq,h⟩ := (sat s).mp h
      exact ⟨a,aq,(sat' a s).mpr h⟩,fun ⟨a,aq,h⟩=>?_⟩
    obtain ⟨ξ,pair⟩ := (sat' a s).mp h
    exact ⟨(trans_kpair_l tc.1 (tc.1 q tc.2.1 a aq) pair).2,(sat s).mpr ⟨a,aq,ξ,pair⟩⟩
  have bf := ZF.finite_defined_image_l J Z hw cond.2.1 ψ η
    (fun a aq=>by obtain ⟨ξ,s,pair⟩ := cond.1.1 a aq; exact ⟨s,(sat' a s).mpr ⟨ξ,pair⟩⟩)
    (fun a _ s t hs ht=>by
      obtain ⟨ξ,pair⟩ := (sat' a s).mp hs
      obtain ⟨ζ,pair'⟩ := (sat' a t).mp ht
      exact (kpair_injective_l W pair pair').2) image
  obtain ⟨U,un⟩ := KP.exists_union K B
  have uf := vp_finite_family_union CW hw bf (fun s sB=>by
    obtain ⟨a,aq,h⟩ := (image s).mp sB
    obtain ⟨ξ,pair⟩ := (sat' a s).mp h
    obtain ⟨ξl,n,nw,fs⟩ := cond.2.2 ξ s ⟨a,pair,aq⟩
    exact vp_finite_fn_graph CW hw nw fs) un
  obtain ⟨Y,prod⟩ := ZF.exists_cartesianProduct Z J q U
  have yf := ZF.finite_product_l J Z hw cond.2.1 uf prod
  let χ : UnarySchema 0 := {code:=closedₛ .existsE (vp_tagged_edge_m (.bound 1) .newest)}
  have χsat v : χ.denote η v↔∃ a,VpTaggedEdge v a := by
    simp only [χ,schema_eval,Formula.satisfies_exists_iff,vp_tagged_edge_sat_l Z.1]; rfl
  obtain ⟨D,dr⟩ := ZF.separation_exists_d Z χ η Y
  have df := ZF.finite_subset_l J Z yf (fun v vD=>((dr v).mp vD).1)
  obtain ⟨C,car⟩ := ZF.exists_cartesianProduct Z J X lam
  let θ : UnarySchema 1 := {code:=closedₛ vp_native_edge_m (.bound 1) .newest}
  have θsat a : θ.denote ρ a↔VpNativeEdge q a := by
    simp only [θ,schema_eval]; exact vp_native_edge_sat_l Z.1 _ _ _
  obtain ⟨p,pr⟩ := ZF.separation_exists_d Z θ ρ C
  have read : VpNativeRead q p := fun a=>(pr a).trans ⟨fun h=>(θsat a).mp h.2,fun h=>by
    obtain ⟨ξ,n,s,u,y,pa,pu,qs,sy⟩ := h
    obtain ⟨ξl,m,mw,fs⟩ := cond.2.2 ξ s qs
    have nw := hw.transitive K m mw n (fs.input_mem_of_pairMember sy)
    exact ⟨(car a).mpr ⟨u,(native.positions u).mpr ⟨ξ,ξl,n,nw,pu⟩,y,
      ol.transitive ξ ξl y (fs.output_mem_of_pairMember sy),pa⟩,(θsat a).mpr ⟨ξ,n,s,u,y,pa,pu,qs,sy⟩⟩⟩
  let τ : BinarySchema 0 := {code:=closedₛ vp_tagged_edge_m (.bound 1) .newest}
  have τsat v a : τ.denote η v a↔VpTaggedEdge v a := by
    simp only [τ,schema_eval]; exact vp_tagged_edge_sat_l Z.1 _ _ _
  have pf := ZF.finite_defined_image_l J Z hw df τ η
    (fun v vD=>by obtain ⟨a,h⟩ := (χsat v).mp ((dr v).mp vD).2; exact ⟨a,(τsat v a).mpr h⟩)
    (fun v _ a a' h h'=>by
      obtain ⟨r,t,ξ,s,n,y,u,pv,pr,ts,pt,pu,pa⟩ := (τsat v a).mp h
      obtain ⟨r',t',ξ',s',n',y',u',pv',pr',ts',pt',pu',pa'⟩ := (τsat v a').mp h'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l W pv pv'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l W pr pr'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l W pt pt'
      obtain rfl := kpair_unique_l W Z.1 pu pu'
      exact kpair_unique_l W Z.1 pa pa')
    (fun a=>by
      constructor
      · intro ap
        obtain ⟨ξ,n,s,u,y,pa,pu,qs,sy⟩ := (read a).mp ap
        obtain ⟨r,pr,rq⟩ := qs
        obtain ⟨t,pt,ts⟩ := sy
        have sB := (image s).mpr ⟨r,rq,(sat' r s).mpr ⟨ξ,pr⟩⟩
        obtain ⟨v,pv⟩ := J.total r t
        have h : VpTaggedEdge v a := ⟨r,t,ξ,s,n,y,u,pv,pr,ts,pt,pu,pa⟩
        exact ⟨v,(dr v).mpr ⟨(prod v).mpr ⟨r,rq,t,(un t).mpr ⟨s,sB,ts⟩,pv⟩,(χsat v).mpr ⟨a,h⟩⟩,(τsat v a).mpr h⟩
      · rintro ⟨v,vD,h⟩
        obtain ⟨r,t,ξ,s,n,y,u,pv,pr,ts,pt,pu,pa⟩ := (τsat v a).mp h
        obtain ⟨r',rq,t',tU,pv'⟩ := (prod v).mp ((dr v).mp vD).1
        obtain ⟨rfl,rfl⟩ := kpair_injective_l W pv pv'
        exact (read a).mpr ⟨ξ,n,s,u,y,pa,pu,⟨r,pr,rq⟩,⟨t,pt,ts⟩⟩)
  have rd {u y} (uy:Entry_d W u y p) := (vp_native_read_entry CW read).mp uy
  have fn : W.IsSetFunction J p := ⟨fun a ap=>by
    obtain ⟨ξ,n,s,u,y,pa,pu,qs,sy⟩ := (read a).mp ap
    exact ⟨u,y,pa⟩,fun u y z uy uz=>by
      obtain ⟨ξ,n,s,pu,qs,sy⟩ := rd uy
      obtain ⟨ξ',n',s',pu',qs',sz⟩ := rd uz
      obtain ⟨rfl,rfl⟩ := kpair_injective_l W pu pu'
      obtain rfl := cond.1.2 ξ s s' qs qs'
      obtain ⟨ξl,m,mw,fs⟩ := cond.2.2 ξ s qs
      exact fs.1.2 n y z sy sz⟩
  refine ⟨p,(native.conditions p).mpr ⟨⟨⟨fn,fun u y uy=>?_⟩,pf⟩,fun u y uy=>?_⟩,read⟩
  · obtain ⟨ξ,n,s,pu,qs,sy⟩ := rd uy
    obtain ⟨ξl,m,mw,fs⟩ := cond.2.2 ξ s qs
    exact ⟨(native.positions u).mpr ⟨ξ,ξl,n,hw.transitive K m mw n (fs.input_mem_of_pairMember sy),pu⟩,
      ol.transitive ξ ξl y (fs.output_mem_of_pairMember sy)⟩
  · obtain ⟨ξ,n,s,pu,qs,sy⟩ := rd uy
    obtain ⟨ξl,m,mw,fs⟩ := cond.2.2 ξ s qs
    exact ⟨ξ,ξl,n,hw.transitive K m mw n (fs.input_mem_of_pairMember sy),pu,fs.output_mem_of_pairMember sy⟩

#print axioms vp_native_read_total
end UltimateL.HODSeat.RelativeDegree.Vopenka
