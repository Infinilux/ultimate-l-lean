import UBDerivedBirthCardinals
import UBDerivedBirthProductABI
import UltimateL_WoodinTailGeometry
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.Intro.WeakCollapse.OrdinaryTailProof
variable {W:Structure.{0}} (CW:W.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
variable {w lam Kp P R:W.Domain} {G:W.Domain→Prop}
local_alias "E"=>extension_l W Z P R P G
variable (e:FullMap W E)
local notation "Stage"=>OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 6500000

include CW in
/-- A later actual ordinary Levy stage is a genuine small tail
extension of the given bounded birth stage. The first generic is
exactly the original initial restriction, and the tail isomorphism
keeps all checked original W values. No independent generic chosen. -/
theorem vp_birth_later_small_tail
    (hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (s t:Stage)(st:W.MemberSubset s.α t.α) :
    let ZS:=ZFC.models_zf_l s.zfc
    let J:=kp_pair_l (ZF.modelsKP ZS)
    ∃Q L:s.model.Domain,∃_O:Cond_order_d s.model Q L Q,
      (∃μ,s.model.mem μ (s.j.map lam)∧s.model.CardinalLessOrEqual J Q μ)∧
      ∃H:s.model.Domain→Prop,∃_g:Generic_d s.model Q L Q H,
        ∃ k:FullMap s.model (extension_l s.model ZS Q L Q H),
          (∀ a,Gval_d s.model Q L Q H a (k.map a))∧
          ∃ q:FullMap (extension_l s.model ZS Q L Q H) t.model,
            Function.Surjective q.map∧∀a,q.map (k.map (s.j.map a))=t.j.map a := by
  intro ZS J
  let Gt:=fun p=>W.mem p t.P₀∧G p
  obtain ⟨B,S,tail⟩:=ordinary_tail_exists CW s.K₀ t.P₀
  obtain ⟨C,U,F,prod,OC,map,graph,onto⟩:=ordinary_tail_factor CW s.low t.low tail (ol.mem s.lt) st hw
  let GJ:=Pull_generic_d W F Gt
  let Ot:=Levy.poset Z t.low
  have rg:=map.regular_l Ot
  obtain ⟨p,pg⟩:=t.gen.inhabited
  have gj:Generic_d W C U C GJ:=reg_generic_l OC Ot Z rg t.gen
    (rg.dense_hit_l Z Ot t.gen pg (fun q hq=>map.dense q hq.1 hq.2.1))
  have iso:=map.ground_l Z OC Ot t.gen
  obtain ⟨b,bp,top⟩:=Levy.top Z hw s.low
  obtain ⟨g₀,gg,j₀,checks,bg,L,h,OH,gh,vr,read,iso'⟩:=
    vp_birth_actual_product_factor Z prod (Levy.poset Z s.low) (tail.poset CW) OC bp top gj
  have inc {p} (pp:W.mem p s.P₀): W.mem p t.P₀ := vp_levy_sub_condition CW st t.low s.low pp
  have eqG : Push_generic_d t.P₀ t.R₀ F GJ=Gt:=by
    obtain ⟨a,ap,atop⟩:=Levy.top Z hw t.low
    have aG:=t.gen.upward p a pg ap (atop p (t.gen.proper p pg).1)
    have localMap:Dmap_at_d C U C t.P₀ t.R₀ t.P₀ F a:=
      ⟨rg,map.functional,fun p q pq=>⟨(map.domain p q pq).2.1,(map.domain p q pq).2.2,atop q (map.domain p q pq).2.1⟩,
        fun q hq=>map.dense q hq.1 hq.2.1⟩
    exact localMap.push_pull_l Z Ot t.gen aG
  have agree : g₀=(fun p=>W.mem p s.P₀∧G p) := by
    funext p
    apply propext
    constructor
    · intro hp
      have pp:= (gg.proper p hp).1
      obtain ⟨v,vh⟩:=gh.inhabited
      obtain ⟨a,ab,rfl⟩:=(j₀.full B v).mp (gh.proper v vh).1
      obtain ⟨d,pair⟩:=I.total p a
      have dC:W.mem d C:=(prod.pair d).mpr ⟨p,pp,a,ab,pair⟩
      obtain ⟨q,qr⟩:=map.total d dC (fun eq=>KP.mem_irrefl_d K C (eq ▸ dC))
      obtain ⟨_,p',a',pair',join⟩:=(graph d q).mp qr
      obtain ⟨rfl,rfl⟩:=kpair_injective_l W pair pair'
      have dG:GJ d:=(read d).mpr ⟨dC,p,a,pair,hp,vh⟩
      have qP:W.mem q t.P₀:=(map.domain d q qr).2.1
      have pq:= (t.low.order q p).mpr ⟨qP,inc pp,fun x px=>(join x).mpr (.inl px)⟩
      have pG: Gt p:=eqG ▸ (show Push_generic_d t.P₀ t.R₀ F GJ p from
        ⟨inc pp,d,q,dG,qr,pq⟩)
      exact ⟨pp,pG.2⟩
    · rintro ⟨pp,pG⟩
      have gp:Gt p:=⟨inc pp,pG⟩
      have push:Push_generic_d t.P₀ t.R₀ F GJ p:=eqG.symm ▸ gp
      obtain ⟨_,d,q,dG,dq,qp⟩:=push
      obtain ⟨_,p',a,pair,p'g,ah⟩:=(read d).mp dG
      obtain ⟨_,p'',a',pair',join⟩:=(graph d q).mp dq
      obtain ⟨rfl,rfl⟩:=kpair_injective_l W pair pair'
      have ab:= (prod.components_l Z (gj.proper d dG).1 pair).2
      exact gg.upward p' p p'g pp ((s.low.order p' p).mpr ⟨(gg.proper p' p'g).1,pp,fun x xp=>
        (join_front tail ab join (old_front CW s.low pp xp)).mp (((t.low.order q p).mp qp).2.2 x xp)⟩)
  subst g₀
  have jEq a : j₀.map a=s.j.map a := by
    obtain ⟨q,ct,_,_⟩:=zf_check_l W Z bp a
    exact Gval_d.unique_l (Levy.poset Z s.low) Z s.gen
      ⟨b,q,bg,ct,checks a q ct⟩ (s.ground a)
  -- The exact tail relation is the one supplied by the two-step
  -- factor, not an independently chosen relation on its domain.
  have is := iso.symm_l.trans_l iso'
  obtain ⟨q,qmem,qi,qo,qover⟩ := is.symm_l
  let T := extension_l s.model ZS (j₀.map B) L (j₀.map B) h
  let qMap : FullMap T t.model := ⟨q,qi,fun a y=>by
    obtain ⟨x,rfl⟩:=qo y
    exact (qmem x a).symm.trans ⟨fun h=>⟨x,h,rfl⟩,fun ⟨b,h,eq⟩=>qi eq ▸ h⟩⟩
  obtain ⟨u,uh⟩:=gh.inhabited
  obtain ⟨k₀,kcheck,kfull,ki⟩:=check_map_l OH ZS gh uh
  let kMap : FullMap s.model T := ⟨k₀,ki,kfull⟩
  have kg a := (gval_check_map_l OH ZS gh uh kMap.map kcheck a (kMap.map a)).mpr rfl
  have align a : qMap.map (kMap.map (s.j.map a))=t.j.map a := by
    have h := (qover a (kMap.map (s.j.map a))).mp (jEq a ▸ kg (s.j.map a))
    exact h.unique_l Ot Z t.gen (t.ground a)
  obtain ⟨δ,δl,tδ,wδ,rδ,slδ⟩:=cof t.α t.lt
  obtain ⟨μ,mδ,size⟩:=vp_probe_small_levy_bound CW hw wδ tδ rδ slδ t.low
  have sub : W.MemberSubset B t.P₀:=fun a ha=>((tail.conditions a).mp ha).1
  obtain ⟨l,li⟩:=ZF.exists_inclusionInjection Z I sub
  obtain ⟨v,vi⟩:=size
  obtain ⟨p,pi⟩:=ZF.exists_compositionInjection Z I li vi
  have bound : s.model.CardinalLessOrEqual J (j₀.map B) (s.j.map μ) :=
    ⟨j₀.map p,jEq μ ▸ image_injection_l (hEN:=ZS.1) (hPN:=KP.exists_pair (ZF.modelsKP ZS)) j₀.map j₀.inj j₀.full pi⟩
  exact ⟨j₀.map B,L,OH,⟨s.j.map μ,s.j.mem.mpr (ol.transitive δ δl μ mδ),bound⟩,
    h,gh,kMap,kg,qMap,qo,align⟩

#print axioms vp_birth_later_small_tail
end UltimateL.HODSeat.RelativeDegree.Vopenka
