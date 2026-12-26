import ColumnZhuBornPrefixProjection
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N : Structure.{0}} (CM : M.Models ZFC) (ZN:N.Models ZF)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)
set_option maxHeartbeats 4000000

include ZN in
/-- The projection of a longer accepted prefix and that of the
entire product are the same genuine generic on a shorter stage.
This is equality of generics, not containment of exact-domain
condition sets. -/
theorem zhu_nested_native_projection
    {w η n l P R Q V B L A:N.Domain}(hw:N.IsOmega w)
    (nw:N.mem n w)(fn:N.IsSetFunctionFromTo J η w A)
    (short:Fp_prefix_d ZN w η n P R)
    (long:Fp_prefix_d ZN w η l Q V)
    (prod:Fp_product_d ZN w η B L)(nl:N.MemberSubset n l)
    {G K:N.Domain→Prop}
    (g:Generic_d N B L B G)(k:Generic_d N Q V Q K)
    (sub:∀q,K q→G q):
    ∀p,Fp_project_d J P G p↔Fp_project_d J P K p:=by
  have hg:=prod.project_generic_l ZN hw nw fn short g
  have hk:=short.project_generic_l ZN long nl k
  have incl p (hp:Fp_project_d J P K p):Fp_project_d J P G p:=by
    obtain ⟨pP,q,qK,qp⟩:=hp
    exact ⟨pP,q,sub q qK,qp⟩
  intro p
  refine ⟨fun hp=>?_,incl p⟩
  exact (Generic_d.mem_iff_compatible_l ZN (short.order_l ZN) hk hp.1).mpr
    (fun q hq=>(Generic_d.mem_iff_compatible_l ZN (short.order_l ZN) hg hp.1).mp hp q (incl q hq))

include CM ZN in
/-- Literal bounded projection reads along a full membership map.
No assumption that the accepted filter is present in the source
rank, nor any all-ordinals assumption, is used. -/
theorem zhu_projection_image
    (e:FullMap N M){P B:N.Domain}{H:M.Domain}
    (hr:M.MemberSubset H (e.map B))
    (qr:∀p,N.mem p P→N.IsSetRelation J p):
    ∀p,Fp_project_d I (e.map P) (fun q=>M.mem q H) p↔
      ∃a,e.map a=p∧Fp_project_d J P (fun q=>M.mem (e.map q) H) a:=by
  have le q p (pp:N.mem p P):Fp_le_d J q p↔Fp_le_d I (e.map q) (e.map p):=by
    let σ:Env N 2:=⟨fun i=>[q,p].get i,fun _=>p⟩
    let φ:=zhu_prefix_le_m (.bound (0:Fin 2)) (.bound 1)
    have rd0:Formula.satisfies σ φ↔ZhuPrefixLe q p:=
      zhu_prefix_le_read ZN.1 σ (.bound 0) (.bound 1)
    have rd1:Formula.satisfies (image_env_l e.map σ) φ↔ZhuPrefixLe (e.map q) (e.map p):=
      zhu_prefix_le_read Z.1 (image_env_l e.map σ) (.bound 0) (.bound 1)
    let σ0:Env N 1:=⟨fun _=>p,fun _=>p⟩
    have r0:ZhuPairRelation p:=by
      intro t tp
      obtain ⟨i,j,a,b,ha,hb,ab⟩:=qr p pp t tp
      exact ⟨b,(ab b).mpr (.inr rfl),i,(hb i).mpr (.inl rfl),
        b,(ab b).mpr (.inr rfl),j,(hb j).mpr (.inr rfl),a,b,ha,hb,ab⟩
    have r1:ZhuPairRelation (e.map p):=(zhu_pair_relation_read Z.1 (image_env_l e.map σ0) .newest).mp
      ((delta0_image_l e.map e.inj e.full (zhu_pair_relation_delta .newest) σ0).mp
        ((zhu_pair_relation_read ZN.1 σ0 .newest).mpr r0))
    exact (zhu_prefix_le_iff ZN (qr p pp)).symm.trans
      (rd0.symm.trans ((delta0_image_l e.map e.inj e.full (zhu_prefix_le_delta ..) σ).trans
        (rd1.trans (zhu_prefix_le_iff Z ((zhu_pair_relation_iff CM).mp r1)))))
  intro p
  constructor
  · rintro ⟨pP,q,qH,qp⟩
    obtain ⟨a,aP,rfl⟩:=(e.full P p).mp pP
    obtain ⟨b,_,rfl⟩:=(e.full B q).mp (hr q qH)
    exact ⟨a,rfl,aP,b,qH,(le b a aP).mpr qp⟩
  · rintro ⟨a,rfl,aP,b,bH,ba⟩
    exact ⟨e.mem.mpr aP,e.map b,bH,(le b a aP).mp ba⟩

include CM ZN in
theorem zhu_nested_projection_image
    (e:FullMap N M)
    {w η n l P R Q V B L A:N.Domain}(hw:N.IsOmega w)
    (nw:N.mem n w)(fn:N.IsSetFunctionFromTo J η w A)
    (short:Fp_prefix_d ZN w η n P R)
    (long:Fp_prefix_d ZN w η l Q V)
    (prod:Fp_product_d ZN w η B L)(nl:N.MemberSubset n l)
    {H K:M.Domain}
    (hs:M.MemberSubset H (e.map B))(ks:M.MemberSubset K (e.map Q))
    (g:Generic_d N B L B (fun q=>M.mem (e.map q) H))
    (k:Generic_d N Q V Q (fun q=>M.mem (e.map q) K))
    (sub:M.MemberSubset K H):
    ∀p,Fp_project_d I (e.map P) (fun q=>M.mem q H) p↔
       Fp_project_d I (e.map P) (fun q=>M.mem q K) p:=by
  have qr p (pp:N.mem p P):N.IsSetRelation J p:=((short.conditions p).mp pp).function.1
  have eq:=zhu_nested_native_projection ZN hw nw fn short long prod nl g k (fun q h=>sub (e.map q) h)
  intro p
  exact (zhu_projection_image CM ZN e hs qr p).trans
    ((exists_congr fun a=>and_congr Iff.rfl (eq a)).trans (zhu_projection_image CM ZN e ks qr p).symm)

#print axioms zhu_nested_native_projection
#print axioms zhu_projection_image
#print axioms zhu_nested_projection_image
end UltimateL.RouteCol
