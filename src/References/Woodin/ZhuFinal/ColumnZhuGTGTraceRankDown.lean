import ColumnZhuGTGTraceLaw
import UBEffectiveDigitNameImage
import UBEffectiveFrameLow
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {M N:Structure.{0}}(Z:M.Models ZF)(W:N.Models ZF)(e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KN" => ZF.modelsKP W
local_alias "I" => kp_pair_l KN
set_option maxHeartbeats 6500000

include Z W in
/-- The fixed literal R*-coded analytic forcing and its exact
weighted digit name reflect to a true lower ZFC rank containing
the named parameters. No rank-Σ_n correctness is required. -/
theorem zhu_gtg_trace_law_down {w H h R F NP idx o Q V τ p:N.Domain}
    (typed:∀r,N.mem r R→N.IsSetFunctionFromTo I r w w)
    (np:Npair_d I w NP)
    (tr:ZhuGTGTraceLaw Z (e.map w) (e.map H) (e.map h) (e.map R) (e.map F)
      (e.map NP) (e.map idx) (e.map o) (e.map Q) (e.map V) (e.map τ) (e.map p)):
    ZhuGTGTraceLaw W w H h R F NP idx o Q V τ p:=by
  obtain ⟨ht,hr,wh,hf,ho,law,ord,bp,pp,top⟩:=tr
  obtain ⟨qr,vr,orr,nt,rows⟩:=law
  obtain ⟨Q0,V0,eqQ,eqV,ord0,qr0,or0⟩:=eff_coded_common Z W e typed np qr orr vr
  obtain rfl:=e.inj eqQ
  obtain rfl:=e.inj eqV
  have vp:N.IsSetRelation I V0:=by
    intro a av
    obtain ⟨u,v,uv⟩:=vr (e.map a) (e.mem.mpr av)
    obtain ⟨u0,v0,p,eq⟩:=image_kpair_pull_l KN Z.1 e.map e.inj e.full uv
    exact ⟨u0,v0,p⟩
  have bp0:N.mem F Q0:=e.mem.mp bp
  obtain ⟨τ0,nm⟩:=eff_digit_name_exists W (w:=w) (R:=R) (N:=NP) bp0
  have upperName:EffDigitName Z (e.map w) (e.map R) (e.map F) (e.map NP) (e.map Q0) (e.map F) (e.map τ):=
    ⟨nt,rows⟩
  obtain rfl:=e.inj (eff_digit_name_image Z W e typed np nm upperName)
  have ht0:N.TransitiveSet H:=fun a ah b ba=>e.mem.mp (ht _ (e.mem.mpr ah) _ (e.mem.mpr ba))
  have hr0:Rd_closed_d H:=fun op a b c ah bh ch v rv=>e.mem.mp (hr op _ _ _ (e.mem.mpr ah)
    (e.mem.mpr bh) (e.mem.mpr ch) _ (eff_rud_graph_image Z W e op rv))
  have hf0:N.IsSetFunctionFromTo I h w H:=fn0_function_l KN ((image_fn0_weak_iff_l KN Z.1 e.map e.inj e.full).mpr
    (fn0_of_function_l K hf))
  have ho0:N.IsSetSurjectiveOnto I h w H:=by
    intro a ah
    obtain ⟨b,bw,ba⟩:=ho (e.map a) (e.mem.mpr ah)
    obtain ⟨b0,bw0,rfl⟩:=(e.full w b).mp bw
    exact ⟨b0,bw0,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair KN) Z.1 ..).mpr ba⟩
  exact ⟨ht0,hr0,e.mem.mp wh,hf0,ho0,⟨qr0,vp,or0,nm.name,nm.rows⟩,ord0,bp0,e.mem.mp pp,
    fun q qq=>(image_entry_iff_l e.map e.inj e.full (KP.exists_pair KN) Z.1 ..).mpr (top _ (e.mem.mpr qq))⟩

#print axioms zhu_gtg_trace_law_down
end UltimateL.RouteCol
