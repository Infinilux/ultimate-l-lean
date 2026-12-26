import ColumnZhuInitialDiagram
import ColumnHCDecodeUnique
import ColumnSolovayDLSyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.Intro.RankMarker.EmptyBasis
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
set_option maxHeartbeats 6000000

set_predicate ZhuMarkedPrefix / zhuMarkedPrefix_m (C α Q) in M using Z.1,K :=
  ⟪KP.ord0_sat_l(α)∧α∈C∧ZhuPrefix(C,α,Q)∧
    ∀a∈C,a∈α∨Formula.satisfies_extensionalEq_iff_eq(a,α)⟫

set_predicate ZhuPredCodeAt / zhuPredCodeAt_m (Q w z f g x b α) in M using Z,Z.1,K,J :=
  ⟪∃c r u P H q,HCDecoded(w,z,f,g,b,c)∧kpair0_sat_l(c,r,u)∧kpair0_sat_l(u,P,H)∧
    ZhuRankAt(Q,x,r,α,q)∧ZhuInitialDiagram(Q,w,x,r,P,H)⟫

set_predicate ZhuInitialCode / zhuInitialCode_m (A w z f g x b) in M using Z,Z.1,K,J :=
  ⟪∃c r u P H,HCDecoded(w,z,f,g,b,c)∧kpair0_sat_l(c,r,u)∧kpair0_sat_l(u,P,H)∧
    ZhuInitialDiagram(A,w,x,r,P,H)⟫

set_predicate ZhuBoundedGood / zhuBoundedGood_m (C t) in M using Z,Z.1,K,J :=
  ⟪∃α Q w x b z f g,ZhuMarkedPrefix(C,α,Q)∧Formula.satisfies_isOmega_iff(w)∧
    Fn0_d(w,w,t)∧Fn0_d(w,w,x)∧Fn0_d(w,w,b)∧GhSplit(w,t,x,b)∧
    (∀a,a∉z)∧NativeIndex(w,f,g)∧ZhuPredCodeAt(Q,w,z,f,g,x,b,α)⟫

noncomputable def zhuBoundedGoodForm:Formula 1 2:=zhuBoundedGood_m (.bound 0) (.bound 1)
theorem zhu_bounded_good_closed:zhuBoundedGoodForm.FreeClosed:=zhuBoundedGood_m_freeClosed _ _ rfl rfl

include Z in
theorem zhu_marked_unique {C α β Q P:M.Domain}(h:ZhuMarkedPrefix C α Q)(h':ZhuMarkedPrefix C β P):α=β∧Q=P:=by
  rcases KP.ordinal_trichotomy_l K h.1 h'.1 with eq|lt|gt
  · subst β
    exact ⟨rfl,Z.1.eq_of_same_members _ _ fun a=>(h.2.2.1 a).trans (h'.2.2.1 a).symm⟩
  · rcases h.2.2.2 β h'.2.1 with h|h
    · exact (KP.mem_irrefl_d K β (h'.1.transitive α lt β h)).elim
    · exact (KP.mem_irrefl_d K α (h ▸ lt)).elim
  · rcases h'.2.2.2 α h.2.1 with h|h
    · exact (KP.mem_irrefl_d K β (h'.1.transitive α h β gt)).elim
    · exact (KP.mem_irrefl_d K β (h ▸ gt)).elim

include Z W in
theorem zhu_marked_across {C α Q:N.Domain}:
    ZhuMarkedPrefix C α Q↔ZhuMarkedPrefix (e.map C) (e.map α) (e.map Q):=by
  constructor
  · rintro ⟨oa,ac,pr,top⟩
    refine ⟨(KP.kp_ord_image_l k K e.map e.inj e.full).mp oa,e.mem.mpr ac,(zhu_prefix_image e).mp pr,?_⟩
    intro a aC
    obtain ⟨a0,ac0,rfl⟩:=(e.full C a).mp aC
    exact (top a0 ac0).elim (fun h=>.inl (e.mem.mpr h)) (fun h=>.inr (congrArg e.map h))
  · rintro ⟨oa,ac,pr,top⟩
    exact ⟨(KP.kp_ord_image_l k K e.map e.inj e.full).mpr oa,e.mem.mp ac,(zhu_prefix_image e).mpr pr,
      fun a ac=>(top (e.map a) (e.mem.mpr ac)).elim (fun h=>.inl (e.mem.mp h)) (fun h=>.inr (e.inj h))⟩

include Z W in
theorem zhu_pred_code_across (ord:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {Q w z f g x b α:N.Domain} (hw:N.IsOmega w)
    (idx:Kc_index_d I w f g) (bf:Fn0_d w w b):
    ZhuPredCodeAt W Q w z f g x b α↔
      ZhuPredCodeAt Z (e.map Q) (e.map w) (e.map z) (e.map f) (e.map g) (e.map x) (e.map b) (e.map α):=by
  constructor
  · rintro ⟨c,r,u,P,H,q,⟨D,T,F,iso⟩,cr,up,rank,diagram⟩
    exact ⟨e.map c,e.map r,e.map u,e.map P,e.map H,e.map q,
      ⟨e.map D,e.map T,e.map F,Kc_iso_d.image_l W Z e.map e.inj e.full iso⟩,
      image_kpair_l e.map e.full cr,image_kpair_l e.map e.full up,
      (zhu_rank_across Z W e ord).mp rank,(zhu_initial_across Z W e ord).mp diagram⟩
  · rintro ⟨c,r,u,P,H,q,⟨D,T,F,iso⟩,cr,up,rank,diagram⟩
    obtain ⟨c0,D0,T0,F0,iso0,rfl⟩:=hc_pull_code_cert W Z e hw idx bf iso
    obtain ⟨r0,u0,cr0,rfl,rfl⟩:=image_kpair_pull_l k Z.1 e.map e.inj e.full cr
    obtain ⟨P0,H0,up0,rfl,rfl⟩:=image_kpair_pull_l k Z.1 e.map e.inj e.full up
    obtain ⟨q0,_,rfl⟩:=ord q (zhu_rank_ord Z rank).2
    exact ⟨c0,r0,u0,P0,H0,q0,⟨D0,T0,F0,iso0⟩,cr0,up0,
      (zhu_rank_across Z W e ord).mpr rank,(zhu_initial_across Z W e ord).mpr diagram⟩

include Z W in
theorem zhu_bounded_good_across (ord:∀a,M.IsOrdinal a→∃b,N.IsOrdinal b∧e.map b=a)
    {C t w:N.Domain} {R x b α Q z f g:M.Domain}
    (hw:N.IsOmega w) (real:Baire_d J (e.map w) R)
    (tf:Fn0_d w w t) (sp:GhSplit Z (e.map w) (e.map t) x b)
    (zero:∀a,¬M.mem a z) (idx:Kc_index_d J (e.map w) f g)
    (packet:ZhuMarkedPrefix (e.map C) α Q):
    ZhuBoundedGood W C t↔ZhuPredCodeAt Z Q (e.map w) z f g x b α:=by
  obtain ⟨R0,rr⟩:=baire_exists_l I W hw
  have move u (ur:N.mem u R0):M.mem (e.map u) R:=
    (real.2 _).mpr (KP.kp_function_from_to_image_l k K e.map e.inj e.full ((rr.2 u).mp ur))
  have bridge {x0 b0:N.Domain} (xf:Fn0_d w w x0)(bf:Fn0_d w w b0)
      (sp0:GhSplit W w t x0 b0):e.map x0=x∧e.map b0=b:=by
    have si:=bool_split_up W Z e rr real move ((rr.2 _).mpr (fn0_function_l k tf))
      ((rr.2 _).mpr (fn0_function_l k xf)) ((rr.2 _).mpr (fn0_function_l k bf)) sp0
    exact gh_split_eq Z real.1 si sp
  have empty {z0:N.Domain}(ze:∀a,¬N.mem a z0):e.map z0=z:=by
    apply Z.1.eq_of_same_members
    intro a
    exact ⟨fun h=>by obtain ⟨a0,h0,_⟩:=(e.full z0 a).mp h; exact (ze a0 h0).elim,
      fun h=>(zero a h).elim⟩
  have digits {f0 g0:N.Domain}(i0:Kc_index_d I w f0 g0):e.map f0=f∧e.map g0=g:=
    kc_index_unique Z (Kc_index_d.image_l W Z e.map e.inj e.full hw i0) idx
  constructor
  · rintro ⟨a,Q0,w0,x0,b0,z0,f0,g0,pk,hw0,_,xf,bf,sp0,ze,ix,h⟩
    have we:=hw0.eq_l W.1 hw
    subst w0
    obtain ⟨ae,qe⟩:=zhu_marked_unique Z ((zhu_marked_across Z W e).mp pk) packet
    obtain ⟨xe,be⟩:=bridge xf bf sp0
    obtain ⟨fe,ge⟩:=digits ((native_index_exact W).mp ix)
    have ez:=empty ze
    have out:=(zhu_pred_code_across Z W e ord hw ((native_index_exact W).mp ix) bf).mp h
    rw [ae,qe,xe,be,fe,ge,ez] at out
    exact out
  · intro h
    obtain ⟨a,ac,rfl⟩:=(e.full C α).mp packet.2.1
    obtainₛ Q0,qr:=⟪v∈C | v∈a⟫
    have qe:e.map Q0=Q:=Z.1.eq_of_same_members _ _ fun v=>(((zhu_prefix_image e).mp qr) v).trans (packet.2.2.1 v).symm
    have pk:ZhuMarkedPrefix C a Q0:=(zhu_marked_across Z W e).mpr (qe.symm ▸ packet)
    obtain ⟨x0,b0,xr,br,sp0⟩:=bool_split_decode W rr ((rr.2 _).mpr (fn0_function_l k tf))
    have xf:=fn0_of_function_l k ((rr.2 _).mp xr)
    have bf:=fn0_of_function_l k ((rr.2 _).mp br)
    obtain ⟨xe,be⟩:=bridge xf bf sp0
    obtain ⟨z0,ze,zw⟩:=hw.1.1
    obtain ⟨f0,g0,ix⟩:=kc_index_exists_l W hw
    obtain ⟨fe,ge⟩:=digits ix
    have ez:=empty ze
    have out:ZhuPredCodeAt Z (e.map Q0) (e.map w) (e.map z0) (e.map f0) (e.map g0) (e.map x0) (e.map b0) (e.map a):=by
      rw [qe,ez,fe,ge,xe,be]
      exact h
    exact ⟨a,Q0,w,x0,b0,z0,f0,g0,pk,hw,tf,xf,bf,sp0,ze,(native_index_exact W).mpr ix,
      (zhu_pred_code_across Z W e ord hw ix bf).mpr out⟩
#print axioms zhu_bounded_good_across
end UltimateL.RouteCol
