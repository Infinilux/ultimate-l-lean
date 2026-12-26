import UltimateL_WoodinGHSteelTailSymmetric
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial

/-! Shift the fixed cofinal sequence only by a genuine finite prefix.
The same closed source assertion, including ordinal parameter β,
is preserved with no new choice of ψ. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem gh_steel_drop_woodin_sequence
    {w o W η : M.Domain} (hw : M.IsOmega w) (empty : ∀ x, ¬ M.mem x o)
    (fa : M.IsSetFunctionFromTo I η w W) (seq : Wd_sequence_d I w η) :
    ∃ κ η', M.IsSetFunctionFromTo I η' w W ∧ Wd_sequence_d I w η' ∧ Cons_d I o κ η' η ∧
      Entry_d M o κ η ∧ ∀ i x, Entry_d M i x η' → ∃ j, Entry_d M j x η ∧ M.SuccessorOf j i := by
  obtain ⟨κ,η',_,fb,cs⟩ := tail_omega_l I Z hw empty fa
  have lift i x (ix : Entry_d M i x η') : ∃ j, Entry_d M j x η ∧ M.SuccessorOf j i := by
    have iw := fb.input_mem_of_pairMember ix
    obtain ⟨j,sj,_⟩ := hw.1.2 i iw
    exact ⟨j,(Cons_d.successor_l I Z hw empty iw sj cs).mpr ix,sj⟩
  have head := (cs.2 o κ).mpr (.inl ⟨rfl,rfl⟩)
  refine ⟨κ,η',fb,⟨fb.1,fb.2.1,?_,?_⟩,cs,head,lift⟩
  · intro i α ix
    obtain ⟨j,ja,_⟩ := lift i α ix
    exact seq.woodin j α ja
  · intro i j α β ij ix jx
    obtain ⟨k,ka,ks⟩ := lift i α ix
    obtain ⟨l,lb,ls⟩ := lift j β jx
    have wi := fb.input_mem_of_pairMember ix
    have wj := fb.input_mem_of_pairMember jx
    have wk := fa.input_mem_of_pairMember ka
    have wl := fa.input_mem_of_pairMember lb
    let K := ZF.modelsKP Z
    have ok := hw.members_areOrdinals K k wk
    have oi := hw.members_areOrdinals K i wi
    have oj := hw.members_areOrdinals K j wj
    have kn : M.MemberSubset k j := fun x hx =>
      ((ks x).mp hx).elim (fun h => oj.transitive i ij x h) (fun e => (Z.1.eq_of_same_members x i e).symm ▸ ij)
    rcases ((hw.isOrdinal K).wellOrder.linear.compare k wk j wj) with eq | inside | bad
    · have e := Z.1.eq_of_same_members k j eq
      exact seq.increasing k l α β (e.symm ▸ ls.predecessor_mem) ka lb
    · exact seq.increasing k l α β ((ls k).mpr (.inl inside)) ka lb
    · exact (KP.mem_irrefl_d K j (kn j bad)).elim

set_option maxHeartbeats 13000000 in
theorem gh_steel_choose_finite_tail
    {w o W : M.Domain}
    (count : ∃ e : Nat → M.Domain, Function.Surjective e) (hw : M.IsOmega w)
    (std : Acc M.mem w) (empty : ∀ x, ¬ M.mem x o)
    {n : Nat} (χ : Formula 1 (n+11)) (cl : χ.FreeClosed) (params : Fin (n+10) → M.Domain)
    {i : M.Domain} (iw : M.mem i w) :
    ∀ {η P U r κ : M.Domain},
      M.IsSetFunctionFromTo I η w W → Wd_sequence_d I w η →
      Fp_product_d Z w η P U → Rp_name_d Z w η P r → Entry_d M i κ η →
      ∃ η' D V s, M.IsSetFunctionFromTo I η' w W ∧ Wd_sequence_d I w η' ∧ Entry_d M o κ η' ∧
        Fp_product_d Z w η' D V ∧ Rp_name_d Z w η' D s ∧
        (∀ j x, Entry_d M j x η' → ∃ t, Entry_d M t x η) ∧
        (GhSteelCheckedTop χ P U o r params ↔ GhSteelCheckedTop χ D V o s params) := by
  refine (std.inv iw).recOn (motive:=fun i _ => M.mem i w → ∀ {η P U r κ : M.Domain},
      M.IsSetFunctionFromTo I η w W → Wd_sequence_d I w η →
      Fp_product_d Z w η P U → Rp_name_d Z w η P r → Entry_d M i κ η →
      ∃ η' D V s, M.IsSetFunctionFromTo I η' w W ∧ Wd_sequence_d I w η' ∧ Entry_d M o κ η' ∧
        Fp_product_d Z w η' D V ∧ Rp_name_d Z w η' D s ∧
        (∀ j x, Entry_d M j x η' → ∃ t, Entry_d M t x η) ∧
        (GhSteelCheckedTop χ P U o r params ↔ GhSteelCheckedTop χ D V o s params))
    (fun i _ ih iw η P U r κ fa seq prod name entry => ?_) iw
  rcases omega_cases_eq_l (ZF.modelsKP Z) hw empty iw with rfl | ⟨j,jw,is⟩
  · exact ⟨η,P,U,r,fa,seq,entry,prod,name,fun j x e => ⟨j,e⟩,Iff.rfl⟩
  · obtain ⟨head,η₁,fb,seq₁,cs,oldHead,rows⟩ := gh_steel_drop_woodin_sequence C hw empty fa seq
    obtain ⟨D,V,p₁⟩ := fp_product_l Z hw fb
    obtain ⟨s,n₁⟩ := rp_name_exists_l Z hw fb p₁
    have moved := (Cons_d.successor_l I Z hw empty jw is cs).mp entry
    have ow := hw.empty_mem_l Z.1 empty
    obtain ⟨one,so,onew⟩ := hw.1.2 o ow
    obtain ⟨next,wNext,rNext⟩ := fb.2.2 o ow
    have oldNext := (Cons_d.successor_l I Z hw empty ow so cs).mpr rNext
    have up := seq.increasing o one head next so.predecessor_mem oldHead oldNext
    obtain ⟨w',_,hw',wn,reg,_,_,_⟩ := seq₁.woodin o next rNext
    have card : M.IsUncountableCardinal I w next := ⟨reg.isCardinal,(hw'.eq_l Z.1 hw) ▸ wn⟩
    have tops := gh_steel_checked_top_drop_first C count hw empty cs fa fb rNext card up prod p₁ name n₁ χ cl params
    obtain ⟨η',D',V',s',fg,seq',here,p₂,n₂,rw',tops'⟩ := ih j is.predecessor_mem jw fb seq₁ p₁ n₁ moved
    exact ⟨η',D',V',s',fg,seq',here,p₂,n₂,fun k x kx => by
      obtain ⟨t,tx⟩ := rw' k x kx
      obtain ⟨q,qx,_⟩ := rows t x tx
      exact ⟨q,qx⟩,tops.trans tops'⟩

#print axioms gh_steel_drop_woodin_sequence
#print axioms gh_steel_choose_finite_tail
end UltimateL.Intro.RankMarker
