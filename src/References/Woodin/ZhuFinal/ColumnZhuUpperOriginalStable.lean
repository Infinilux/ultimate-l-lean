import ColumnZhuComposedTraceImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
variable {M N E:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(ZE:E.Models ZF)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

include Z W ZE in
/-- The actual stable named source in the upper common collapse
ground is obtained from one genuine original successful trace.
The same receiver also gives the earlier-rank coverage in its
actual native analytic forcing extension; no assumption that the
ambient has only old reals is made. -/
theorem zhu_upper_original_stable (i:FullMap M E)(j:FullMap N E)
    {w U z:M.Domain}{w' U' z':N.Domain}
    (d:ZhuCheckedCertDeck Z w U z)(d':ZhuCheckedCertDeck W w' U' z')
    (io:∀a,E.IsOrdinal a→∃a₀,M.IsOrdinal a₀∧i.map a₀=a)
    (jo:∀a,E.IsOrdinal a→∃a₀,N.IsOrdinal a₀∧j.map a₀=a)
    (uw:i.map U=j.map U')
    {r RE:E.Domain}
    (rr:E.IsSetFunctionFromTo JE r (i.map w) (i.map w))
    (p:ZhuTraceFrame ZE (d.image Z ZE i rr))
    (a:ZhuCheckedTraceParams W d')
    (ha:p.H=j.map a.H)(hb:p.h=j.map a.h)(rc:p.R=j.map a.R)
    {P L b τ x f g X':N.Domain}(ord:Cond_order_d N P L P)
    (bp:N.mem b P)(top:∀q,N.mem q P→Rd_entry_d q b L)(nt:Name_d N P τ)
    {G:N.Domain→Prop}(gen:Generic_d N P L P G)
    (e:FullMap N (extension_l N W P L P G))
    (ground:∀c,Gval_d N P L P G c (e.map c))
    (t:FullMap (extension_l N W P L P G) E)(comp:∀x,t.map (e.map x)=j.map x)
    (all:∀a,E.IsOrdinal a→∃a₀,(extension_l N W P L P G).IsOrdinal a₀∧t.map a₀=a)
    {u:(extension_l N W P L P G).Domain}(uv:Qval_d N P L P G τ u)(ue:t.map u=r)
    (rr0:(extension_l N W P L P G).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (preserves_zf_l ord W gen))) u (e.map w') (e.map w'))
    (real':Baire_d JE (j.map w') RE)(dc':Dc_d JE (j.map w'))
    {X:M.Domain}(xx:i.map X=j.map X')(fixed:ZhuFixedWitness X' a.R x f g)
    (hit:∃α,ZhuTraceFrame.Body ZE p α (i.map X))
    (earlier:∀r a,ZhuJointCertDeck.Hit ZE (d.image Z ZE i rr) r a→
      ∀b,E.mem b a→∃s,ZhuJointCertDeck.Hit ZE (d.image Z ZE i rr) s b):
    (∃p₀ β B,N.mem p₀ P∧G p₀∧ZhuStableLeast zhuCertTraceFormula P L b p₀ τ a.packet a.R x f g β B)∧
    ∀r α,ZhuJointCertDeck.Hit (preserves_zf_l ord W gen) (d'.image W (preserves_zf_l ord W gen) e rr0) r α→
      ∀α₀,(extension_l N W P L P G).mem α₀ α→
        ∃s,ZhuJointCertDeck.Hit (preserves_zf_l ord W gen) (d'.image W (preserves_zf_l ord W gen) e rr0) s α₀:=by
  let V:=preserves_zf_l ord W gen
  let d0:=a.stableDeck W P L b b τ x f g ord bp bp top nt
  let s:=zhu_checked_trace_generic W a P L b b τ x f g ord bp bp top nt gen e ground u uv rr0
  have rr':E.IsSetFunctionFromTo JE r (j.map w') (j.map w'):=by
    have rf:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair (ZF.modelsKP ZE)) t.map t.inj t.full rr0
    rw [comp w',ue] at rf;exact rf
  let q:=a.genericImage W ZE j rr'
  have shared:=zhu_original_shared_trace Z W ZE i j d d' io jo uw rr rr' p q ha hb rc
  have cmp:=zhu_checked_trace_image_composed W V ZE e t j comp a ue rr0 rr'
  have vreal:Baire_d JE (t.map s.cert.w) RE:=by change Baire_d JE (t.map (e.map w')) RE; rw [comp]; exact real'
  have vdc:Dc_d JE (t.map s.cert.w):=by change Dc_d JE (t.map (e.map w'));rw [comp];exact dc'
  have zw:E.mem (t.map (e.map z')) (t.map s.cert.w):=t.mem.mpr (e.mem.mpr d'.zw)
  have ne:t.map (e.map z')≠t.map s.cert.one:=fun h=>d'.ne (e.inj (t.inj h))
  have be:=zhu_bad_rank_pack_image V ZE t (d'.image W V e rr0).hw (zhu_bad_rank_pack_image W V e d'.hw d'.badEq)
  have bs:=zhu_bad_rank_pack_image V ZE t (d'.image W V e rr0).hw (zhu_bad_rank_pack_image W V e d'.hw d'.badStrict)
  have yes:∃α,ZhuTraceFrame.Body ZE (s.frame.image V ZE t) α (t.map (e.map X')):=by
    obtain ⟨α,hα⟩:=hit
    refine ⟨α,?_⟩
    rw [comp X',←xx]
    exact (cmp.1 α (i.map X)).mpr ((shared.1 α (i.map X)).mp hα)
  have start:=zhu_ambient_stable_start W ZE d0 s t all vreal vdc zw ne be bs fixed yes
  refine ⟨start,?_⟩
  apply zhu_earlier_coverage_down V ZE t s.cert vreal vdc zw ne be bs
  intro r α ha β bα
  obtain ⟨t₀,ht⟩:=earlier r α ((shared.2 r α).mpr ((cmp.2 r α).mp ha)) β bα
  exact ⟨t₀,(cmp.2 t₀ β).mpr ((shared.2 t₀ β).mp ht)⟩

#print axioms zhu_upper_original_stable
end UltimateL.RouteCol
