import ColumnFixedMarkerRootHull
import ColumnVpODCountedSubset
import ColumnHCActualCode
import ColumnFixedHCSeed
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1800000

/-- Exact local HC witness for an original hereditary OD source
model and the entire old marker family. A true root q is transferred
by actual elementary collapse and then by a single real HC code.
This does not turn the countable witness into a full-real Ready model. -/
theorem fixed_hc_hod_root_capture {w R S y q U H T x : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (yr : M.mem y R) (seed : Seed (M:=M) S y U) (qp : KPair_d M q S y)
    (cap : ∀r,M.mem r R→Ob_d q r→La_d U r)
    {v C₀ : (relativeModel Z U).Domain}
    (vw : v.val=w) (ch : C₀.val=H) (hc : HCActual (M:=relativeModel Z U) v C₀)
    (thod : Hb_d q T)
    (tr : M.TransitiveSet T) (sub : M.MemberSubset H T) (xh : M.mem x H)
    (root : GhNativeRootDecoder (M:=M) T x decode) :
    ∃B : (relativeModel Z U).Domain,(relativeModel Z U).TransitiveSet B∧
      HCActual (M:=relativeModel Z U) v B∧M.MemberSubset H B.val∧
      GhNativeRootDecoder (M:=relativeModel Z U) B ⟨x,la_transitive_l U (ZF.models_kpi_l Z) seed.transitive C₀.property (ch.symm ▸ xh)⟩ decode := by
  let N := relativeModel Z U
  let W := la_model_zf_l U Z seed.transitive
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let Q := hb_model_l Z q
  let V := hb_model_zf_l Z q
  let AC := hb_model_zfc_l Z q
  let k := kp_pair_l (ZF.modelsKP V)
  let j : FullMap Q M := ⟨Subtype.val,fun _ _ eq=>Subtype.ext eq,
    fun a b=>⟨fun h=>⟨⟨b,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨c,h,eq⟩=>eq ▸ h⟩⟩
  have all := relative_factor_all_hb Z real.1 ord (fn0_of_function_l K ((real.2 y).mp yr)) seed qp
  let i : FullMap N Q := ⟨fun a=>⟨a.val,all _ a.property⟩,fun _ _ eq=>Subtype.ext (congrArg (fun a : Q.Domain=>a.val) eq),
    fun a b=>⟨fun h=>⟨⟨b.val,la_transitive_l U (ZF.models_kpi_l Z) seed.transitive a.property h⟩,h,Subtype.ext rfl⟩,
      fun ⟨c,h,eq⟩=>eq ▸ h⟩⟩
  obtain ⟨v₀,vω⟩ := ZF.exists_omega W
  have ew : e.map v₀=w := (real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K vω)).symm
  have vω' : N.IsOmega v := (e.inj (ew.trans vw.symm)) ▸ vω
  have vQ : Q.IsOmega (i.map v) := image_omega_kp_l i.map i.inj i.full W (ZF.modelsKP V) vω'
  have hcQ := hc_actual_image W V i hc
  let TQ : Q.Domain := ⟨T,thod⟩
  let xQ : Q.Domain := ⟨x,ha_trans_l (all _ C₀.property) (ch.symm ▸ xh)⟩
  have trQ : Q.TransitiveSet TQ := fun a at' b ba=>tr a.val at' b.val ba
  have subQ : Q.MemberSubset (i.map C₀) TQ := fun a ah=>sub a.val (ch ▸ ah)
  have xhQ : Q.mem xQ (i.map C₀) := by change M.mem x C₀.val; rw [ch]; exact xh
  have rootQ : GhNativeRootDecoder (M:=Q) TQ xQ decode := (gh_exact_native_root_full_image (M:=M) j trQ decode_closed).mpr root
  obtain ⟨B,bt,bhc,marks,rb⟩ := fixed_hc_marker_root_hull AC vQ hcQ trQ subQ xhQ rootQ
  obtain ⟨z,ze,zv⟩ := vω'.1.1
  obtain ⟨f,g,idx⟩ := kc_index_exists_l W vω'
  have capture r (rf : Fn0_d (i.map v) (i.map v) r) : ∃c : N.Domain,e.map c=j.map r := by
    have fM := (rq_fn_image_l V Z j.map j.inj j.full ..).mp rf
    have rw : j.map (i.map v)=w := vw
    have rR := (real.2 r.val).mpr (fn0_function_l K (rw ▸ fM))
    exact ⟨⟨r.val,cap _ rR (oa_bracket_l.mp (ha_oa_l r.property))⟩,rfl⟩
  obtain ⟨_,_,B',_,_,cert,eq⟩ := hc_capture_actual_code V W Z j e vQ vω'
    ze idx capture bhc
  obtain ⟨S₁,Y,G,code⟩ := cert
  have gf := fn0_function_l (ZF.modelsKP W) code.fn_l
  have bij : N.IsSetBijectionFromTo J G S₁ Y := ⟨⟨gf,fun a b c ac bc=>code.2.2.2.2.2.2.1 a (gf.input_mem_of_pairMember ac) b (gf.input_mem_of_pairMember bc) c (gf.output_mem_of_pairMember ac) ac bc⟩,code.2.2.2.2.2.1⟩
  obtain ⟨L,inv⟩ := ZF.exists_inverseBijection W J bij
  obtain ⟨i₀,ii⟩ := ZF.exists_inclusionInjection W J code.1
  obtain ⟨L',li⟩ := ZF.exists_compositionInjection W J inv.1 ii
  have hcB : HCActual (M:=N) v B' := ⟨Y,L',code.2.2.2.1,gf.output_mem_of_pairMember code.root_l,
    fn0_of_function_l (ZF.modelsKP W) li.1,fun a _ b _ n _ an bn=>li.2 a b n an bn⟩
  have btM := image_transitive_l j.map j.full bt
  have bt' : N.TransitiveSet B' := fun a ba t ta=>
    e.mem.mp ((eq.symm ▸ btM) (e.map a) (e.mem.mpr ba) (e.map t) (e.mem.mpr ta))
  have marksM : M.MemberSubset H B'.val := by
    intro z hz
    change M.mem z (e.map B')
    rw [eq]
    exact marks ⟨z,ha_trans_l (all _ C₀.property) (ch.symm ▸ hz)⟩ (show M.mem z C₀.val from ch.symm ▸ hz)
  have rootM := (gh_exact_native_root_full_image j bt decode_closed).mp rb
  let xN : N.Domain := ⟨x,la_transitive_l U (ZF.models_kpi_l Z) seed.transitive C₀.property (ch.symm ▸ xh)⟩
  have root' : GhNativeRootDecoder (M:=N) B' xN decode := (gh_exact_native_root_full_image (M:=M) e bt' decode_closed).mpr (eq.symm ▸ rootM)
  exact ⟨B',bt',hcB,marksM,root'⟩

#print axioms fixed_hc_hod_root_capture
end UltimateL.RouteCol
