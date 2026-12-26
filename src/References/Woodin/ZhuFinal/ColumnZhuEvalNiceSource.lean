import ColumnZhuNiceVoteValue
import YesMetaZFC.SetTheory.CumulativeOmega

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4700000

/-- Every actual evaluated natural relation has a literal old nice name
and child-closed support IN the finite-reflecting collapsed ground rank,
with its actual valuation on the same low-stage hit generic. This uses
the one explicitly reflected nice-name theorem, not full ZFC of W0. -/
theorem zhu_eval_nice_source
    {w χ H c R X d T δ V Q G y α D HF W0 F0 D' : M.Domain}
    (hw : M.IsOmega w) (reg : M.IsRegularCardinal I χ) (above : M.mem w χ)
    (hH : H_d I χ H) (model : Smem_d I c H R)
    (sub : Ssub_d I c d H R X T) (elem : Selem_d I w c d)
    (wX : M.mem w X) (vX : M.mem V X) (qX : M.mem Q X)
    (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V) (wV : M.mem w V)
    (carrier : Ct_carrier_d I w V Q)
    (gr : ∀ a,M.mem a G↔ZhuCapturedCondition X Q a)
    (hy : ZhuEvalValue X G y)
    (yrel : ∀ p,M.mem p y→∃ i,M.mem i w∧∃ j,M.mem j w∧KPair_d M p i j)
    (dr : V_d I α D) (dl : M.IsLimitOrdinal α)
    (wD : M.mem w D) (qD : M.mem Q D)
    (hf : V_d I w HF) (hfX : M.mem HF X) (hfD : M.mem HF D)
    (wt : M.TransitiveSet W0) (wi : Mc_iso_d X W0 F0)
    (wread : ∀ x z,Rd_entry_d x z F0↔M.mem x X∧Mc_value_d X x z)
    (de : Rd_entry_d D D' F0) (reflects : Lr_reflect_d zhuNiceVoteExistFormula D) :
    ∃ K τ S,M.mem τ D'∧M.mem S D'∧
      (∀ q,M.mem q K↔∃ p,M.mem p G∧Rd_entry_d p q F0) ∧ Nv_value_d K S τ y := by
  let tr := ZF.h_transitive_l I Z hH
  let dt := v_transitive_l I dr
  let hft := v_transitive_l I hf
  let hn : Nonempty {x // M.mem x X} := ⟨⟨w,wX⟩⟩
  obtain ⟨a,aG,f,fX,B,BX,fn,t,ta,ht,ty⟩ := hy
  have ag := (gr a).mp aG
  obtain ⟨A,AX,au⟩ := mh_union_l CM hw reg above hH model sub elem ag.2.1
  obtain ⟨P,Vote,PX,VX,prod,tab⟩ := zhu_captured_digit_table CM hw reg above hH model sub elem wX qX ag.2.1 AX fX BX
  have pD := ZF.v_product_mem_l I Z dr dl wD wD prod
  obtain ⟨D0,dprod⟩ := ZF.exists_cartesianProduct Z I P Q
  have VD := v_subset_mem_l I dr (ZF.v_product_mem_l I Z dr dl pD qD dprod)
    (fun p hp=>by obtain ⟨d,dd,b,bq,pp,_⟩ := tab.1 p hp;exact (dprod p).mpr ⟨d,dd,b,bq,pp⟩)
  have vread : ∀ i j p,M.mem i w→M.mem j w→KPair_d M p i j→
    (Rd_entry_d i j y↔∃ b,M.mem b G∧Rd_entry_d p b Vote) := by
    intro i j p iw jw pp
    exact (zhu_captured_digit_read CM hw reg above hH model sub elem wX vX lim rank wV
      carrier ag.1 ag.2.1 AX fX BX au fn ta ht ty prod tab iw jw pp).trans
        (exists_congr fun b=>and_congr (gr b).symm Iff.rfl)
  have gs : M.MemberSubset G X := fun a ah=>((gr a).mp ah).2.1
  obtain ⟨V0,K,_,ve,kread,vr⟩ := zhu_ground_vote_transfer_exact CM hw reg above hH model sub elem wX wt wi wread gs VX vread
  obtain ⟨Q0,q0W,qe⟩ := wi.function.2.1 Q qX
  obtain ⟨a0,_,ae⟩ := wi.function.2.1 a ag.2.1
  obtain ⟨HF0,_,he⟩ := wi.function.2.1 HF hfX
  obtain ⟨P0,_,pe⟩ := wi.function.2.1 P PX
  have hfcount := ZFC.v_omega_countable_l CM hw hf
  have hfinside := ch_countable_subset_l CM hw reg above hH model sub elem wX hfX hfcount
  have hfeq : HF=HF0 := mc_fixed_subset_l (ZF.models_kpi_l Z) hft hfinside (fun _ h=>h) ((wread HF HF0).mp he).2
  have pHF : M.MemberSubset P HF := by
    intro p hp
    obtain ⟨i,iw,j,jw,pp⟩ := (prod p).mp hp
    exact ZF.v_kpair_mem_l Z (hw.isLimitOrdinal (ZF.modelsKP Z)) hf (ZF.v_ordinal_mem_l I Z hf iw)
      (ZF.v_ordinal_mem_l I Z hf jw) pp
  have peq := mc_fixed_subset_l (ZF.models_kpi_l Z) hft hfinside pHF ((wread P P0).mp pe).2
  subst HF0 P0
  have aD := dt Q qD a ag.1
  have qD' := (wi.member Q D Q0 D' qe de).mp qD
  have aD' := (wi.member a D a0 D' ae de).mp aD
  have hD' := (wi.member HF D HF D' he de).mp hfD
  have pD' := (wi.member P D P D' pe de).mp pD
  have vD' := (wi.member Vote D V0 D' ve de).mp VD
  have aq := (wi.member a Q a0 Q0 ae qe).mp ag.1
  have ak := (kread a0).mpr ⟨a,aG,ae⟩
  have kq : M.MemberSubset K Q0 := by
    intro z zk
    obtain ⟨p,pg,pz⟩ := (kread z).mp zk
    exact (wi.member p Q z Q0 pz qe).mp ((gr p).mp pg).1
  obtain ⟨C,J,τ,S,_,_,τD',SD',frame⟩ := zhu_rank_nice_name CM hw tr model sub elem hn wt wi dt de
    ⟨⟨Q,qD⟩⟩ ⟨⟨Q0,qD'⟩⟩ reflects qD aD hfD pD VD qD' aD' hD' pD' vD' qe ae he pe ve aq hft
  have read p : M.mem p y↔M.mem p P∧∃ b,M.mem b K∧Rd_entry_d p b V0 := by
    constructor
    · intro py
      obtain ⟨i,iw,j,jw,pp⟩ := yrel p py
      exact ⟨(prod p).mpr ⟨i,iw,j,jw,pp⟩,(vr i j p iw jw pp).mp ⟨p,pp,py⟩⟩
    · rintro ⟨pP,hit⟩
      obtain ⟨i,iw,j,jw,pp⟩ := (prod p).mp pP
      obtain ⟨q,qp,qy⟩ := (vr i j p iw jw pp).mpr hit
      exact (kpair_unique_l M Z.1 qp pp) ▸ qy
  exact ⟨K,τ,S,τD',SD',kread,zhu_nice_vote_value_actual CM hft pHF frame ak kq read⟩

#print axioms zhu_eval_nice_source
end UltimateL.RouteCol
