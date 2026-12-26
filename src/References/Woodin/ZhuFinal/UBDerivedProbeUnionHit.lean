import UBDerivedProbeUnionTransport
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W:Structure.{0}} (CW:W.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CW
local_alias "K"=>ZF.modelsKP Z
local_alias "I"=>kp_pair_l K
variable {w lam Kp P R:W.Domain} {G:W.Domain→Prop}
local_alias "E"=>extension_l W Z P R P G
variable (e:FullMap W E)
local notation "Stage"=>OrdinaryHCStage (w:=w) (δ:=lam) CW e
set_option maxHeartbeats 5000000

include CW in
theorem vp_fixed_probe_union_hit (count:∃ d:Nat→W.Domain,Function.Surjective d)
    {B Rw H D X G0 A Γ Y F d HT HS Tp Tn:W.Domain}(hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃ κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (tab:W.IsSetFunctionFromTo I H lam D)
    (read:∀α p,Rd_entry_d α p H→VpBoundedProbe CW w Rw B lam α p)
    (u:VpProbeUnionData CW w Rw B lam H X G0 A Γ Y F d HT HS Tp Tn)
    (s:Stage){x:s.model.Domain}(xr:Fn0_d (s.j.map w) (s.j.map w) x):
    ∃δ,W.mem δ lam∧
      let J:=kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))
      ∃q,s.model.IsSetFunctionFromTo J q (s.j.map w) (s.j.map Y)∧
        (Branch_d (s.j.map F) (s.j.map Tp) q∨Branch_d (s.j.map F) (s.j.map Tn) q)∧
        s.model.IsLeftFunctionProjection J x q (s.j.map w) (s.j.map w)∧
        ∀n p,Rd_entry_d n p q→∃i v α β,KPair_d s.model p i v∧KPair_d s.model v α β∧
          s.model.mem i (s.j.map w)∧s.model.mem α (s.j.map δ)∧s.model.mem β (s.j.map δ):=by
  obtain ⟨α,p,κ,Q,L,μ,Y₀,F₀,T,S,αl,ap,pack,μl,pair,b,bf,br,bx⟩:=vp_fixed_probe_stage_hit CW e count hw ol cof tab read s xr
  obtain ⟨δ,δl,aδ,mδ⟩ : ∃δ,W.mem δ lam∧W.mem α δ∧W.mem μ δ:=by
    rcases KP.ordinal_trichotomy_l K (ol.mem αl) (ol.mem μl) with eq|lt|gt
    · obtain ⟨δ,dl,ad,_,_,_⟩:=cof α αl
      exact ⟨δ,dl,ad,eq ▸ ad⟩
    · obtain ⟨δ,dl,md,_,_,_⟩:=cof μ μl
      exact ⟨δ,dl,(ol.mem dl).transitive μ md α lt,md⟩
    · obtain ⟨δ,dl,ad,_,_,_⟩:=cof α αl
      exact ⟨δ,dl,ad,(ol.mem dl).transitive α ad μ gt⟩
  let ZS:=ZFC.models_zf_l s.zfc
  let KS:=ZF.modelsKP ZS
  let J:=kp_pair_l KS
  have ws:=image_omega_kp_l s.j.map s.j.inj s.j.full Z KS hw
  have letters:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair KS) s.j.map s.j.inj s.j.full u.letters
  have tags:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair KS) s.j.map s.j.inj s.j.full u.tags
  have alphabet:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair KS) s.j.map s.j.inj s.j.full u.alphabet
  have small:=image_fseq_l Z ZS s.j.map s.j.inj s.j.full hw ws u.small
  have big:=image_fseq_l Z ZS s.j.map s.j.inj s.j.full hw ws u.words
  have drop:=vp_probe_drop_image Z ZS s.j.map s.j.inj s.j.full u.drop
  have y0:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair KS) s.j.map s.j.inj s.j.full pair.2.1
  have f0:=image_fseq_l Z ZS s.j.map s.j.inj s.j.full hw ws pair.2.2.1
  have msub:s.model.MemberSubset (s.j.map μ) (s.j.map lam):=(image_subset_iff_l s.j.map s.j.inj s.j.full).mpr (ol.transitive.memberSubset μl)
  have ysub:s.model.MemberSubset (s.j.map Y₀) (s.j.map X):=fun p pp=>by
    obtain ⟨i,iw,β,bm,pai⟩:=(y0 p).mp pp
    exact (letters p).mpr ⟨i,iw,β,msub β bm,pai⟩
  have lift {H₁ U₁ V:W.Domain}(aV:Rd_entry_d α V H₁)(nodes:VpIndexUnionRead Z d F H₁ U₁)
      (bV:Branch_d (s.j.map F₀) (s.j.map V) b):
      ∃q,s.model.IsSetFunctionFromTo J q (s.j.map w) (s.j.map Y)∧
        Branch_d (s.j.map F) (s.j.map U₁) q∧s.model.IsLeftFunctionProjection J x q (s.j.map w) (s.j.map w)∧
        ∀n p,Rd_entry_d n p q→∃i v α β,KPair_d s.model p i v∧KPair_d s.model v α β∧
          s.model.mem i (s.j.map w)∧s.model.mem α (s.j.map δ)∧s.model.mem β (s.j.map δ):=by
    obtain ⟨bwide,bt⟩:=vp_widen_branch_literal ZS ysub f0 small bf bV
    obtain ⟨tagged,tag⟩:=vp_index_tagged_exists ZS (s.j.map d) (s.j.map F) (s.j.map α) (s.j.map V)
    obtain ⟨q,qf,qb,qx,qread⟩:=vp_index_tagged_lift ZS ws (s.j.mem.mpr αl) tags alphabet letters big small drop tag bwide bt bx
    have rr:=vp_index_union_read_image Z ZS s.j u.drop.1 u.words nodes
    have aV':Rd_entry_d (s.j.map α) (s.j.map V) (s.j.map H₁):=
      (image_entry_iff_l s.j.map s.j.inj s.j.full (KP.exists_pair K) ZS.1 _ _ _).mp aV
    refine ⟨q,qf,?_,qx,?_⟩
    · intro v vf vq
      obtain ⟨_,mark,zz,zV,rec⟩:=(tag v).mp (qb v vf vq)
      exact (rr v).mpr ⟨vf,s.j.map α,s.j.map V,aV',mark,zz,zV,rec⟩
    · intro n p np
      obtain ⟨a,na,i,β,v,ap,pv,pp⟩:=qread n p np
      obtain ⟨i',iw,β',bm,ap'⟩:=(y0 a).mp (bf.output_mem_of_pairMember na)
      obtain ⟨rfl,rfl⟩:=kpair_injective_l s.model ap ap'
      exact ⟨i,v,s.j.map α,β,pp,pv,iw,s.j.mem.mpr aδ,
        (image_subset_iff_l s.j.map s.j.inj s.j.full).mpr ((ol.mem δl).transitive.memberSubset mδ) β bm⟩
  have pos:Rd_entry_d α T HT:=(u.posRead α T).mpr ⟨αl,p,κ,Q,L,μ,Y₀,F₀,S,ap,pack⟩
  have neg:Rd_entry_d α S HS:=(u.negRead α S).mpr ⟨αl,p,κ,Q,L,μ,Y₀,F₀,T,ap,pack⟩
  rcases br with br|br
  · obtain ⟨q,qf,qb,qx,bound⟩:=lift pos u.posNodes br
    exact ⟨δ,δl,q,qf,.inl qb,qx,bound⟩
  · obtain ⟨q,qf,qb,qx,bound⟩:=lift neg u.negNodes br
    exact ⟨δ,δl,q,qf,.inr qb,qx,bound⟩

#print axioms vp_fixed_probe_union_hit
end UltimateL.HODSeat.RelativeDegree.Vopenka
