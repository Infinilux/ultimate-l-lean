import UltimateL_WoodinSteelNamedSharpPadded
/-! In one comparison ground, encode the actual marked table into a single
set of Baire reals and obtain all the real degrees of L(C,R) below it. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 4600000 in
theorem measured_named_sharp_real_code {w R C S κ μ : M.Domain} (real : Baire_d I w R)
    (std : Omega_std_d (M:=M) w) (cr : M.MemberSubset C R) (s : Seed (M:=M) C R S)
    (meas : Measurable_d I κ) (inf : M.IsInfiniteCardinal I w μ) (small : M.CardinalLessOrEqual I R μ)
    (μκ : M.mem μ κ) :
    ∃ (M₀ : MeasuredNamedChart CM w R C S κ) (V F o l t D' Y : M.Domain), V_d I w V ∧
      M.IsSetInjectionFromTo I F V w ∧ Num_d 0 o ∧ Num_d 1 l ∧ Num_d 2 t ∧
      (∀ row, M.mem row D' ↔ NamedTableRow (M:=M) w V o l t C R M₀.D row) ∧
      (∀ {n q hdr mask key row raw j}, M.mem n w → M.IsSetFunctionFromTo I q n R →
        M.mem key V → KPair_d M key hdr mask → KPair_d M row key q →
        NamedPatch (M:=M) o l t C R mask q raw → KPair_d M j hdr raw →
        (M.mem row D' ↔ M.mem j M₀.D)) ∧
      (∀ y, M.mem y Y ↔ M.mem y R ∧ SharpRow Z w R o l F D' y) ∧
      ∀ {A}, M.MemberSubset A R → La_d S A → Reduces (M:=M) w R A Y := by
  obtain ⟨ch⟩ := measurable_named_chart CM real std cr s meas inf small μκ
  obtain ⟨o,zero,ow⟩ := real.1.1.1
  obtain ⟨l,one⟩ := num_exists_l K 1
  obtain ⟨t,two⟩ := num_exists_l K 2
  have lim : M.IsLimitOrdinal w := ⟨real.1.isOrdinal K,⟨o,ow⟩,fun a aw => by
    obtain ⟨b,su,bw⟩ := real.1.1.2 a aw
    exact ⟨b,bw,su.predecessor_mem⟩⟩
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z lim.1
  obtain ⟨F,hf⟩ := ZFC.v_omega_countable_l CM real.1 rank
  obtain ⟨D',exactD,tab⟩ := named_normalize_table Z (C:=C) (R:=R) (V:=V) (o:=o) (l:=l) (t:=t) real.1 ch.D
  obtain ⟨Y,read⟩ := sharp_diagram_exists Z w R o l F D'
  refine ⟨ch,V,F,o,l,t,D',Y,rank,hf,zero,one,two,exactD,tab,read,?_⟩
  intro A ar con
  obtain ⟨term,val⟩ := ch.terms ar con
  have ax := named_real_set_captured CM real inf small cr s meas.1 μκ ch.layer ar con
  let bX := ch.trans ch.B ch.weak.point
  obtain ⟨a,n,r,nw,query⟩ := bp_real_member_query_l Z real.1 meas.1.1 ch.source.1 ch.ords bX
    ch.weak.point ch.weak (smem_ext_l I ch.source.1 ch.source.2 ch.trans Z.1) ch.family
    ch.blueprint ch.ind term.val term.property val
  obtainₛ x₀,id := ⟪idₛ(w)⟫ using I
  have xR := (real.2 x₀).mpr id.1.1
  obtain ⟨_,j₀,_,⟨hdr,ac,jc⟩,jJ,_⟩ := query x₀ ((ch.point _).mpr (.inl xR))
  obtain ⟨c',hc,_,_,hp⟩ := (ch.family.domain j₀).mp jJ
  obtain ⟨a',ha,_,_,ap⟩ := (ch.family.labels c').mp hc
  obtain rfl : hdr=c' := (kpair_injective_l M jc hp).1
  obtain rfl : a=a' := (kpair_injective_l M ac ap).1
  obtain ⟨_,_,_,form⟩ := (ch.family.codes a).mp ha
  have hv := ZF.v_kpair_mem_l Z lim rank (sformula_finite_rank_l Z real.1 rank form)
    (ZF.v_ordinal_mem_l I Z rank nw) ac
  obtain ⟨xs,mask,m,mv,mw,pack⟩ := named_padded_rows Z real rank ch.point zero one two xR r
  obtain ⟨key,kc⟩ := I.total hdr mask
  have kv := ZF.v_kpair_mem_l Z lim rank hv mv kc
  obtain ⟨k,kw,idx⟩ := hf.1.2.2 key kv
  obtain ⟨h,fh,hl⟩ := ZF.exists_constantFunction Z I (source:=w) kw
  apply encoded_row Z real zero one hf idx ((real.2 h).mpr fh) ((hl o k).mpr ⟨ow,rfl⟩) read (xs:=xs)
  intro x xr
  obtain ⟨raw,j,rows,⟨hdr',ac',jc'⟩,_,truth⟩ := query x ((ch.point x).mpr (.inl xr))
  obtain rfl : hdr=hdr' := kpair_unique_l M Z.1 ac ac'
  obtain ⟨q,qs,qf,patched⟩ := pack x xr raw rows
  obtain ⟨row,rc⟩ := I.total key q
  refine ⟨q,row,qs,rc,(tab mw qf kv kc rc patched jc').trans (truth.trans ?_)⟩
  exact (ch.source.2 x A).trans ((and_iff_right (bX _ ((ch.point x).mpr (.inl xr)))).trans (and_iff_right ax))

#print axioms measured_named_sharp_real_code
end UltimateL.Intro.RankMarker.SteelCaseTwo
