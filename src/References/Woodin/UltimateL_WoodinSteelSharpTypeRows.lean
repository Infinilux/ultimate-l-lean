import UltimateL_WoodinSteelSharpRelativeTypes
import UltimateL_WoodinSteelNamedSharpDiagram
import YesMetaZFC.Model.SetTheory.EM.FormulaColoring
/-! Transpose the full satisfaction questions for a fixed ordinal word into
one actual set of reals. Formula labels are numbered in ZF. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_option maxHeartbeats 2000000 in
theorem sharp_query_code {w R o l f V c m p j : M.Domain} (real : Baire_d I w R)
    (zero : Num_d 0 o) (one : Num_d 1 l) (hf : M.IsSetInjectionFromTo I f V w)
    (cv : M.mem c V) (mw : M.mem m w) (pf : M.IsSetFunctionFromTo I p m R) (jp : KPair_d M j c p) :
    ∃ b, M.mem b R ∧ ∀ D, SharpRow Z w R o l f D b ↔ M.mem j D := by
  obtain ⟨k,kw,ck⟩ := hf.1.2.2 c cv
  obtain ⟨h,hf',hl⟩ := ZF.exists_constantFunction Z I (source:=w) kw
  have ow := num_mem_l Z.1 real.1 zero
  have hk := (hl o k).mpr ⟨ow,rfl⟩
  have hr := (real.2 h).mpr hf'
  obtain ⟨u,ur,_,uc⟩ := rs_pack_exists_l Z real mw pf
  let xs : List {r // M.mem r R} := [⟨u,ur⟩,⟨h,hr⟩]
  obtain ⟨v,vs⟩ := wt_seq_exists_l I K (fun i => (xs.get i).val)
  obtain ⟨t,two⟩ := num_exists_l K 2
  have tw := num_mem_l Z.1 real.1 two
  have vf := vs.function_l I K two (fun i => (xs.get i).property)
  obtain ⟨b,br,_,bc⟩ := rs_pack_exists_l Z real tw vf
  have uo : Rd_entry_d (M:=M) o u v := (vs.entries _ _).mpr ⟨0,zero,rfl⟩
  have h₁ : Rd_entry_d (M:=M) l h v := (vs.entries _ _).mpr ⟨1,one,rfl⟩
  refine ⟨b,br,fun D => ⟨?_,fun jd => ?_⟩⟩
  · rintro ⟨t',_,v',u',h',k',c',p',m',j',ff,bc',uo',h₁',hk',ck',_,fb,uc',j'p,inD⟩
    obtain rfl : v=v' := rs_code_unique_l Z real vf (fn0_function_l K ff) bc bc'
    obtain rfl : u=u' := vf.1.2 _ _ _ uo uo'
    obtain rfl : h=h' := vf.1.2 _ _ _ h₁ h₁'
    obtain rfl : k=k' := hf'.1.2 _ _ _ hk hk'
    obtain rfl : c=c' := hf.2 _ _ _ ck ck'
    obtain rfl : p=p' := rs_code_unique_l Z real pf (fn0_function_l K fb) uc uc'
    exact (kpair_unique_l M Z.1 j'p jp) ▸ inD
  · exact ⟨t,tw,v,u,h,k,c,p,m,j,fn0_of_function_l K vf,bc,uo,h₁,hk,ck,mw,fn0_of_function_l K pf,uc,jp,jd⟩

set_predicate SharpAtWord / sharpAtWord_m (w κ c X B u J s D) in M using I,Z.1 :=
  ⟪∀ j, j ∈ D ↔ j ∈ J ∧ mc_at_sat_l(w,κ,c,X,B,u,j,s)⟫

set_option maxHeartbeats 3500000 in
theorem real_rows_for_native_types {w R κ c X u Q : M.Domain} (real : Baire_d I w R) (pow : M.IsPowerSetOf Q R) :
    ∃ S F, Fseq_space_d I w κ S ∧ M.IsSetFunctionFromTo I F S Q ∧
      ∀ {a v G z n m p s t A}, Sformula_d I w a v G z → M.mem n w → M.mem m w → Fn0_d m R p →
        Fn0_d n κ s → Fn0_d n κ t → Rd_entry_d s A F → Rd_entry_d t A F →
        (Mc_truth_d I w c X R u n a p s ↔ Mc_truth_d I w c X R u n a p t) := by
  obtain ⟨C,Cp,S,P,T,J,A,F,family⟩ := mc_family_exists_l Z real.1 κ c X R u
  obtain ⟨f,ff⟩ := scode_countable_l I Z real.1 family.codes
  obtainₛ iW,id := ⟪idₛ(w)⟫ using I
  have wi : M.IsInfiniteCardinal I w w := ⟨ZF.omega_cardinal_l I Z real.1,⟨iW,id.1⟩⟩
  obtain ⟨num,hf⟩ := ZF.infinite_product_l I Z real.1 wi ⟨f,ff⟩ ⟨iW,id.1⟩ family.labels
  obtain ⟨o,zero,_⟩ := real.1.1.1
  obtain ⟨l,one⟩ := num_exists_l K 1
  obtainₛ (point) table,tab,read := ⟪s ∈ S ↦ Y ∈ Q | ∃ D, SharpAtWord(w,κ,c,X,R,u,J,s,D) ∧
    ∀ b, b ∈ Y ↔ b ∈ R ∧ SharpRow(w,R,o,l,num,D,b)⟫ using I
  case value =>
    intro s _
    obtainₛ D,raw := ⟪j ∈ J | mc_at_sat_l(w,κ,c,X,R,u,j,s)⟫
    obtain ⟨Y,code⟩ := sharp_diagram_exists Z w R o l num D
    refine ⟨Y,(pow Y).mpr (fun b h => ((code b).mp h).1),⟨D,raw,code⟩,?_⟩
    rintro Y' ⟨D',raw',code'⟩
    obtain rfl := Z.1.eq_of_same_members D D' (fun j => (raw j).trans (raw' j).symm)
    exact Z.1.eq_of_same_members Y Y' (fun b => (code b).trans (code' b).symm)
  refine ⟨S,table,family.tuples,tab,?_⟩
  intro a v G z n m p s t V form nw mw pf sf tf sv tv
  obtain ⟨j,jJ,task,_⟩ := family.index_l Z ((family.codes a).mpr ⟨v,G,z,form⟩) nw
    ((family.params p).mpr ⟨m,mw,fn0_function_l K pf⟩)
  obtain ⟨hdr,hc,jp⟩ := task
  obtain ⟨hdr',hT,p',_,jp'⟩ := (family.domain j).mp jJ
  obtain ⟨rfl,rfl⟩ := I.injective jp jp'
  obtain ⟨b,br,test⟩ := sharp_query_code Z real zero one hf hT mw (fn0_function_l K pf) jp
  obtain ⟨_,D,dr,dy⟩ := (read s V).mp sv
  obtain ⟨_,D',dr',dy'⟩ := (read t V).mp tv
  have eq : M.mem j D ↔ M.mem j D' :=
    (test D).symm.trans (((and_iff_right br).symm.trans ((dy b).symm.trans (dy' b))).trans ((and_iff_right br).trans (test D')))
  have hit r (rf : Fn0_d n κ r) :
      Mc_at_d I w κ c X R u j r ↔ Mc_truth_d I w c X R u n a p r := by
    constructor
    · rintro ⟨a',n',p',h,_,yes⟩
      obtain ⟨rfl,rfl,rfl⟩ := Mc_task_d.unique_l I (show Mc_task_d I j a n p from ⟨hdr,hc,jp⟩) h
      exact yes
    · exact fun yes => ⟨a,n,p,⟨hdr,hc,jp⟩,fn0_function_l K rf,yes⟩
  exact (hit s sf).symm.trans ((and_iff_right jJ).symm.trans
    ((dr j).symm.trans (eq.trans ((dr' j).trans ((and_iff_right jJ).trans (hit t tf))))))

#print axioms real_rows_for_native_types
end UltimateL.Intro.RankMarker.SteelCaseTwo
