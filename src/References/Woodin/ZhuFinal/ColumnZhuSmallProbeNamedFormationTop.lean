import ColumnZhuNamedProbePair
import ColumnZhuSmallProbeFormation
import ColumnZhuLowNativeTop

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000

/-- Exact formation retaining the actual high map of the same nonstationary probe. -/
theorem zhu_small_probe_named_formation_with_top
    {w D lam α κ χ δ θ m Vχ Vδ Vθ Vm a:M.Domain}
    (hw:M.IsOmega w) (inf:M.IsInfiniteCardinal I w lam)
    (ακ:M.mem α κ) (κχ:M.mem κ χ) (χδ:M.mem χ δ)
    (δθ:M.mem δ θ) (θlam:M.mem θ lam) (δm:M.mem δ m)
    (cardκ:M.IsUncountableCardinal I w κ) (cardδ:M.IsCardinal I δ)
    (wχ:M.mem w χ) (regχ:M.IsRegularCardinal I χ) (strχ:M.IsStrongLimitCardinal I χ)
    (wθ:M.mem w θ) (regθ:M.IsRegularCardinal I θ) (strθ:M.IsStrongLimitCardinal I θ)
    (regm:M.IsRegularCardinal I m) (strm:M.IsStrongLimitCardinal I m)
    (rχ:V_d I χ Vχ) (rδ:V_d I δ Vδ) (rθ:V_d I θ Vθ) (rm:V_d I m Vm)
    (aM:M.mem a Vm)
    (nonstat:∀s:ZhuSmallProbeDraft CM w D lam α χ Vχ Vδ Vm a,
      Fseq_space_d I w κ s.p.val→
      (∀b e,Entry_d M b e s.q.val↔M.mem b s.p.val∧M.mem e s.p.val∧M.MemberSubset e b)→
      ZhuPosetTop s.p.val s.q.val s.σ.val→M.CardinalLessOrEqual I s.p.val κ→
      ¬Cs_stationary_d I w s.X s.S s.C):
    ∃ s:ZhuNonstationaryProbe CM zhuStableContinuationFormula zhuStableContinuationFormula_closed w D lam α,
      s.κ=κ ∧ Nonempty (ZhuProbeHighData CM s Vm a):=by
  obtain ⟨X,c,RX,d,RH,j,a0,xδ,tr,src,dst,cert,hcert,jmap,sub,χX,vX,wX,aX,fix,fixχ,fixV,mapA,rankX⟩:=
    vp_fixed_query_small_source CM hw wχ regχ strχ χδ cardδ δm regm strm rχ rδ rm aM
  obtain ⟨P,space⟩:=ZF.fseq_space_exists_l I Z hw κ
  have wV:=ZF.v_ordinal_mem_l I Z rχ wχ
  have κV:=ZF.v_ordinal_mem_l I Z rχ κχ
  have pV:=ZF.v_fseq_mem_l I Z rχ regχ.isLimitOrdinal hw wV κV space
  obtain ⟨Q,order,O,rel⟩:=subset_order_l M Z P
  obtain ⟨PQ,prod⟩:=ZF.exists_cartesianProduct Z I P P
  have PQV:=ZF.v_product_mem_l I Z rχ regχ.isLimitOrdinal pV pV prod
  have qV:=v_subset_mem_l I rχ PQV (fun t ht=>by
    obtain ⟨b,e,be⟩:=rel t ht
    have edge:Entry_d M b e Q:=⟨t,be,ht⟩
    have h:=(order b e).mp edge
    exact (prod t).mpr ⟨b,h.1,e,h.2.1,be⟩)
  obtain ⟨z,empty,zw⟩:=hw.1.1
  have zV:=ZF.v_ordinal_mem_l I Z rχ ((regχ.isCardinal.1.transitive w wχ) z zw)
  have zP: M.mem z P:=(space z).mpr ⟨z,zw,ds_empty_fun_l I empty⟩
  have valid:∃b,M.mem b P∧b≠P:=⟨z,zP,fun h=>KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ zP)⟩
  have xθ:=ZF.v_mono_l I Z rδ rθ (regθ.isCardinal.1.transitive.memberSubset δθ) X xδ
  let N:=smdl_structure_l I (R:=RX) src.1.2.1
  let p:N.Domain:=⟨P,sub P pV⟩
  let q:N.Domain:=⟨Q,sub Q qV⟩
  let σ:N.Domain:=⟨z,sub z zV⟩
  obtain ⟨S,fs⟩:=ZF.fseq_space_exists_l I Z hw X
  obtain ⟨C,bad⟩:=zhu_bad_family Z zhuStableContinuationFormula zhuStableContinuationFormula_closed
    w χ Vχ X P Q z a0 D
  let s:ZhuSmallProbeDraft CM w D lam α χ Vχ Vδ Vm a:={
    X:=X, c:=c, RX:=RX, d:=d, RH:=RH, j:=j, a0:=a0, C:=C, S:=S,
    xδ:=xδ, tr:=tr, src:=src, dst:=dst, cert:=cert, highCert:=hcert,
    sourceMap:=jmap, sub:=sub, χX:=χX, vX:=vX, wX:=wX, aX:=aX,
    fix:=fix, fixχ:=fixχ, fixV:=fixV, mapA:=mapA, rankX:=rankX,
    p:=p, q:=q, σ:=σ, pV:=pV, qV:=qV, σV:=zV, O:=O, empty:=empty, fseq:=fs, bad:=bad,
    finish:=fun ns=>{
    κ:=κ, χ:=χ, θ:=θ, X:=X, c:=c, RX:=RX, V:=Vχ, Uθ:=Vθ, a:=a0, C:=C, S:=S,
    ακ:=ακ, κlam:=inf.1.1.transitive θ θlam κ
      (regθ.isCardinal.1.transitive δ δθ κ (cardδ.1.transitive χ χδ κ κχ)),
    card:=cardκ, θlam:=θlam, src:=src, tr:=tr, cert:=cert,
    wx:=wX, χx:=χX, ax:=aX, above:=wχ, reg:=regχ, str:=strχ, rankV:=rχ, sub:=sub, vX:=vX,
    wθ:=wθ, regθ:=regθ, strθ:=strθ, rankθ:=rθ, xθ:=xθ,
    p:=p, q:=q, σ:=σ, pV:=pV, qV:=qV, O:=O, space:=space, order:=order, empty:=empty,
    valid:=valid, fseq:=fs, bad:=bad, nonstat:=ns } }
  have top:ZhuPosetTop P Q z:=⟨zP,fun b hb=>(order b z).mpr ⟨hb,zP,fun a ha=>(empty a ha).elim⟩⟩
  have κinf:M.IsInfiniteCardinal I w κ:=⟨cardκ.1,ZF.exists_inclusionInjection Z I
    (cardκ.1.1.transitive.memberSubset cardκ.2)⟩
  obtain ⟨ι,ii⟩:=ZF.exists_identityBijection Z I κ
  have size:=ZF.fseq_bound_l I Z hw κinf ⟨ι,ii.1⟩ space
  let s0:=s.finish (nonstat s space order top size)
  exact ⟨s0,rfl,⟨{d:=d,RH:=RH,j:=j,dst:=dst,trans:=v_transitive_l I rm,cert:=hcert,map:=jmap, fix:=fix,mapA:=mapA,sigmaV:=zV}⟩⟩


#print axioms zhu_small_probe_named_formation_with_top
end UltimateL.RouteCol
