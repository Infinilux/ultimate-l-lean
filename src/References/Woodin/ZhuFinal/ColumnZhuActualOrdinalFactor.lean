import ColumnZhuGenericFactorCompare
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
set_option maxHeartbeats 3000000

include Z ZE in
/-- The actual ordinal factor equality of Zhu pp.4–5: every ordinal-valued
old function of a real name, modulo the true positive generic, has the
same literal ordinal rank as a ground function on degrees modulo the
actual cone measure. Model-theoretic countability and external
wellfoundedness are not assumed. The values lie in one arbitrary
ordinal γ; varying γ gives all ordinal sections by Replacement. -/
theorem zhu_actual_ordinal_factor (e:FullMap M E) {w R D b C U P L F γ:M.Domain} {H:E.Domain}
    (hw:M.IsOmega w) (dc:Dc_d J w)
    (B:ZhuDegreeData Z R D b C)
    (ul:Maximal_d (ℳ:=M) D U) (cc:Cc_d w D U)
    (cone:ZhuConeMeasure (M:=M) D C U)
    (pc:∀p,M.mem p P↔M.MemberSubset p R∧ZhuPositive (M:=M) b D C p)
    (order:∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧M.MemberSubset p q)
    (hsub:E.MemberSubset H (e.map P))
    (gen:Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (space:M.IsFunctionSpace J F R γ) (ord:M.IsOrdinal γ) (ne:∃o,M.mem o γ):
    ∃I δ k G q Q,M.IsOrdinal δ∧
      (∀f,M.mem f I↔M.mem f F∧ZhuInvariant (M:=M) b f)∧
      M.IsSetFunctionFromTo J k I δ∧M.IsSetSurjectiveOnto J k I δ∧
      M.IsFunctionSpace J G D γ∧M.IsSetFunctionFromTo J q G δ∧M.IsSetSurjectiveOnto J q G δ∧
      E.IsOrdinal (e.map δ)∧E.IsSetFunctionFromTo JE Q (e.map F) (e.map δ)∧
      E.IsSetSurjectiveOnto JE Q (e.map F) (e.map δ)∧
      (∀f h a c,Rd_entry_d f a k→Rd_entry_d h c q→ZhuFactor (M:=M) b f h→a=c)∧
      (∀f a,Rd_entry_d f a k→Rd_entry_d (e.map f) (e.map a) Q)∧
      ∀f g a b,Rd_entry_d (e.map f) a Q→Rd_entry_d (e.map g) b Q→
        (a=b↔ZhuGenericEq e H f g)∧(E.mem a b↔ZhuGenericLt e H f g):=by
  obtain ⟨I,δ,k,G,q,od,inv,kf,ko,gspace,qf,qo,qr,kr⟩:=
    zhu_invariant_ordinal_rank Z hw dc B.map B.onto ul cc space ord ne
  have comp f g a c (fa:Rd_entry_d f a k) (gc:Rd_entry_d g c k):
      (a=c↔ZhuGenericEq e H f g)∧(M.mem a c↔ZhuGenericLt e H f g):=by
    have fi: M.mem f I:=kf.input_mem_of_pairMember fa
    have gi: M.mem g I:=kf.input_mem_of_pairMember gc
    obtain ⟨h,hf,fac⟩:=zhu_invariant_factor Z B.map B.onto ((space f).mp ((inv f).mp fi).1) ((inv f).mp fi).2
    obtain ⟨t,tf,gac⟩:=zhu_invariant_factor Z B.map B.onto ((space g).mp ((inv g).mp gi).1) ((inv g).mp gi).2
    obtain ⟨u,ud,hu⟩:=qf.2.2 h ((gspace h).mpr hf)
    obtain ⟨v,vd,tv⟩:=qf.2.2 t ((gspace t).mpr tf)
    have ae:=kr f h a u fa hu fac
    have ce:=kr g t c v gc tv gac
    have cmp:=qr h t u v hu tv
    have large:=zhu_generic_factor_compare Z B pc order gen ul cone hf tf fac gac
    exact ⟨(show a=c↔u=v from ae ▸ ce ▸ Iff.rfl).trans (cmp.1.trans large.1),
      (show M.mem a c↔M.mem u v from ae ▸ ce ▸ Iff.rfl).trans (cmp.2.trans large.2)⟩
  have bodies:=zhu_generic_bodies Z B pc order hsub gen
  have cover:=zhu_generic_invariant_cover Z B pc order gen space inv ord ne
  obtain ⟨Q,eod,Qf,Qo,lit,read⟩:=zhu_generic_ordinal_rank Z ZE e bodies
    (fun f fi=>((inv f).mp fi).1) (fun f ff=>(space f).mp ff) od kf ko cover comp
  exact ⟨I,δ,k,G,q,Q,od,inv,kf,ko,gspace,qf,qo,eod,Qf,Qo,kr,lit,read⟩

#print axioms zhu_actual_ordinal_factor
end UltimateL.RouteCol
