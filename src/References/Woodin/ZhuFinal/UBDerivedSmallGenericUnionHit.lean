import UBDerivedProbeUnionTransport
import UBDerivedSmallGenericProbeHit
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
theorem vp_fixed_probe_small_union_hit (count:∃ d:Nat→W.Domain,Function.Surjective d)
    {B Rw H D X G0 A Γ Y F d HT HS Tp Tn:W.Domain}(hw:W.IsOmega w)(ol:W.IsOrdinal lam)
    (cof:∀α,W.mem α lam→∃ κ,W.mem κ lam∧W.mem α κ∧W.mem w κ∧
      W.IsRegularCardinal I κ∧W.IsStrongLimitCardinal I κ)
    (tab:W.IsSetFunctionFromTo I H lam D)
    (read:∀α p,Rd_entry_d α p H→VpBoundedProbe CW w Rw B lam α p)
    (u:VpProbeUnionData CW w Rw B lam H X G0 A Γ Y F d HT HS Tp Tn)
    {P₀ R₀:W.Domain} {g:W.Domain→Prop}
    (O:Cond_order_d W P₀ R₀ P₀)(gg:Generic_d W P₀ R₀ P₀ g)
    (smallBound:∃β,W.mem β lam∧W.CardinalLessOrEqual I P₀ β)
    (k:FullMap W (extension_l W Z P₀ R₀ P₀ g))
    (kg:∀a,Gval_d W P₀ R₀ P₀ g a (k.map a))
    {x:(extension_l W Z P₀ R₀ P₀ g).Domain}(xr:Fn0_d (k.map w) (k.map w) x):
    ∃δ,W.mem δ lam∧
      let J:=kp_pair_l (ZF.modelsKP (preserves_zf_l O Z gg))
      ∃q,(extension_l W Z P₀ R₀ P₀ g).IsSetFunctionFromTo J q (k.map w) (k.map Y)∧
        (Branch_d (k.map F) (k.map Tp) q∨Branch_d (k.map F) (k.map Tn) q)∧
        (extension_l W Z P₀ R₀ P₀ g).IsLeftFunctionProjection J x q (k.map w) (k.map w)∧
        ∀n p,Rd_entry_d n p q→∃i v α β,KPair_d (extension_l W Z P₀ R₀ P₀ g) p i v∧KPair_d (extension_l W Z P₀ R₀ P₀ g) v α β∧
          (extension_l W Z P₀ R₀ P₀ g).mem i (k.map w)∧(extension_l W Z P₀ R₀ P₀ g).mem α (k.map δ)∧(extension_l W Z P₀ R₀ P₀ g).mem β (k.map δ):=by
  obtain ⟨α,p,κ,Q,L,μ,Y₀,F₀,T,S,αl,ap,pack,μl,pair,b,bf,br,bx⟩:=vp_fixed_probe_small_generic_hit CW count hw tab read O gg smallBound k kg xr
  obtain ⟨δ,δl,aδ,mδ⟩ : ∃δ,W.mem δ lam∧W.mem α δ∧W.mem μ δ:=by
    rcases KP.ordinal_trichotomy_l K (ol.mem αl) (ol.mem μl) with eq|lt|gt
    · obtain ⟨δ,dl,ad,_,_,_⟩:=cof α αl
      exact ⟨δ,dl,ad,eq ▸ ad⟩
    · obtain ⟨δ,dl,md,_,_,_⟩:=cof μ μl
      exact ⟨δ,dl,(ol.mem dl).transitive μ md α lt,md⟩
    · obtain ⟨δ,dl,ad,_,_,_⟩:=cof α αl
      exact ⟨δ,dl,ad,(ol.mem dl).transitive α ad μ gt⟩
  let ZS:=preserves_zf_l O Z gg
  let KS:=ZF.modelsKP ZS
  let J:=kp_pair_l KS
  have ws:=image_omega_kp_l k.map k.inj k.full Z KS hw
  have letters:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair KS) k.map k.inj k.full u.letters
  have tags:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair KS) k.map k.inj k.full u.tags
  have alphabet:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair KS) k.map k.inj k.full u.alphabet
  have small:=image_fseq_l Z ZS k.map k.inj k.full hw ws u.small
  have big:=image_fseq_l Z ZS k.map k.inj k.full hw ws u.words
  have drop:=vp_probe_drop_image Z ZS k.map k.inj k.full u.drop
  have y0:=image_product_l (hEN:=ZS.1) (hPN:=KP.exists_pair KS) k.map k.inj k.full pair.2.1
  have f0:=image_fseq_l Z ZS k.map k.inj k.full hw ws pair.2.2.1
  have msub:(extension_l W Z P₀ R₀ P₀ g).MemberSubset (k.map μ) (k.map lam):=(image_subset_iff_l k.map k.inj k.full).mpr (ol.transitive.memberSubset μl)
  have ysub:(extension_l W Z P₀ R₀ P₀ g).MemberSubset (k.map Y₀) (k.map X):=fun p pp=>by
    obtain ⟨i,iw,β,bm,pai⟩:=(y0 p).mp pp
    exact (letters p).mpr ⟨i,iw,β,msub β bm,pai⟩
  have lift {H₁ U₁ V:W.Domain}(aV:Rd_entry_d α V H₁)(nodes:VpIndexUnionRead Z d F H₁ U₁)
      (bV:Branch_d (k.map F₀) (k.map V) b):
      ∃q,(extension_l W Z P₀ R₀ P₀ g).IsSetFunctionFromTo J q (k.map w) (k.map Y)∧
        Branch_d (k.map F) (k.map U₁) q∧(extension_l W Z P₀ R₀ P₀ g).IsLeftFunctionProjection J x q (k.map w) (k.map w)∧
        ∀n p,Rd_entry_d n p q→∃i v α β,KPair_d (extension_l W Z P₀ R₀ P₀ g) p i v∧KPair_d (extension_l W Z P₀ R₀ P₀ g) v α β∧
          (extension_l W Z P₀ R₀ P₀ g).mem i (k.map w)∧(extension_l W Z P₀ R₀ P₀ g).mem α (k.map δ)∧(extension_l W Z P₀ R₀ P₀ g).mem β (k.map δ):=by
    obtain ⟨bwide,bt⟩:=vp_widen_branch_literal ZS ysub f0 small bf bV
    obtain ⟨tagged,tag⟩:=vp_index_tagged_exists ZS (k.map d) (k.map F) (k.map α) (k.map V)
    obtain ⟨q,qf,qb,qx,qread⟩:=vp_index_tagged_lift ZS ws (k.mem.mpr αl) tags alphabet letters big small drop tag bwide bt bx
    have rr:=vp_index_union_read_image Z ZS k u.drop.1 u.words nodes
    have aV':Rd_entry_d (k.map α) (k.map V) (k.map H₁):=
      (image_entry_iff_l k.map k.inj k.full (KP.exists_pair K) ZS.1 _ _ _).mp aV
    refine ⟨q,qf,?_,qx,?_⟩
    · intro v vf vq
      obtain ⟨_,mark,zz,zV,rec⟩:=(tag v).mp (qb v vf vq)
      exact (rr v).mpr ⟨vf,k.map α,k.map V,aV',mark,zz,zV,rec⟩
    · intro n p np
      obtain ⟨a,na,i,β,v,ap,pv,pp⟩:=qread n p np
      obtain ⟨i',iw,β',bm,ap'⟩:=(y0 a).mp (bf.output_mem_of_pairMember na)
      obtain ⟨rfl,rfl⟩:=kpair_injective_l (extension_l W Z P₀ R₀ P₀ g) ap ap'
      exact ⟨i,v,k.map α,β,pp,pv,iw,k.mem.mpr aδ,
        (image_subset_iff_l k.map k.inj k.full).mpr ((ol.mem δl).transitive.memberSubset mδ) β bm⟩
  have pos:Rd_entry_d α T HT:=(u.posRead α T).mpr ⟨αl,p,κ,Q,L,μ,Y₀,F₀,S,ap,pack⟩
  have neg:Rd_entry_d α S HS:=(u.negRead α S).mpr ⟨αl,p,κ,Q,L,μ,Y₀,F₀,T,ap,pack⟩
  rcases br with br|br
  · obtain ⟨q,qf,qb,qx,bound⟩:=lift pos u.posNodes br
    exact ⟨δ,δl,q,qf,.inl qb,qx,bound⟩
  · obtain ⟨q,qf,qb,qx,bound⟩:=lift neg u.negNodes br
    exact ⟨δ,δl,q,qf,.inr qb,qx,bound⟩

#print axioms vp_fixed_probe_small_union_hit
end UltimateL.HODSeat.RelativeDegree.Vopenka
