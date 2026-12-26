import ColumnZhuSplitRemovalRank
import UltimateL_WoodinGHPathUnion
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
/-- The actual union of an increasing path of finite words with
cofinal lengths is a branch. The words may jump many levels. -/
theorem zhu_split_path_union {w X F T H D:M.Domain}
    (hw:M.IsOmega w)(space:Fseq_space_d J w X F)(tree:Tree_d F T)
    (hf:M.IsSetFunctionFromTo J H w D)(sub:M.MemberSubset D T)
    (inc:Cc_increasing_d J H)
    (cof:∀i,M.mem i w→∃j s n,Rd_entry_d j s H∧M.mem i n∧
      M.IsSetFunctionFromTo J s n X):
    ∃f,M.IsSetFunctionFromTo J f w X∧Branch_d F T f∧Cc_union_d J H f:=by
  obtainₛ P,prod:=⟪w × X⟫ using J
  obtainₛ f,read:=⟪v∈P|∃i s,rd_entry0_sat_l(i,s,H)∧v∈s⟫
  have stage {i s}(is:Rd_entry_d i s H):∃n,M.mem n w∧M.IsSetFunctionFromTo J s n X:=
    (space s).mp (tree.1 s (sub s (hf.output_mem_of_pairMember is)))
  have un:Cc_union_d J H f:=by
    intro v
    refine ⟨fun vf=>((read v).mp vf).2,?_⟩
    rintro ⟨i,s,is,vs⟩
    obtain ⟨n,nw,sf⟩:=stage is
    obtain ⟨a,an,b,bx,pair⟩:=(fn0_of_function_l K sf).1 v vs
    exact (read v).mpr ⟨(prod v).mpr ⟨a,hw.transitive K n nw a an,b,bx,pair⟩,i,s,is,vs⟩
  have entry {a b}(ab:Rd_entry_d a b f):∃i s,Rd_entry_d i s H∧Rd_entry_d a b s:=by
    obtain ⟨v,pair,vf⟩:=ab
    obtain ⟨i,s,is,vs⟩:=(un v).mp vf
    exact ⟨i,s,is,v,pair,vs⟩
  have common {i j s t}(is:Rd_entry_d i s H)(jt:Rd_entry_d j t H):
      M.MemberSubset s t∨M.MemberSubset t s:=by
    rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem (hf.input_mem_of_pairMember is))
      ((hw.isOrdinal K).mem (hf.input_mem_of_pairMember jt)) with eq|lt|gt
    · obtain rfl:=hf.1.2 i s t is (eq.symm▸jt)
      exact .inl (fun _=>id)
    · exact .inl (inc i j s t lt is jt)
    · exact .inr (inc j i t s gt jt is)
  have finite:Fn0_d w X f:=by
    refine ⟨fun d h=>(prod d).mp ((read d).mp h).1,?_,?_⟩
    · intro a aw
      obtain ⟨j,s,n,js,an,sf⟩:=cof a aw
      obtain ⟨b,bx,ab⟩:=sf.2.2 a an
      obtain ⟨v,av,vs⟩:=ab
      exact ⟨b,bx,v,av,(un v).mpr ⟨j,s,js,vs⟩⟩
    · intro a _ b _ c _ ab ac
      obtain ⟨i,s,is,sb⟩:=entry ab
      obtain ⟨j,t,jt,tc⟩:=entry ac
      rcases common is jt with st|ts
      · obtain ⟨_,_,tf⟩:=stage jt
        obtain ⟨v,av,vs⟩:=sb
        exact tf.1.2 a b c ⟨v,av,st v vs⟩ tc
      · obtain ⟨_,_,sf⟩:=stage is
        obtain ⟨v,av,vt⟩:=tc
        exact sf.1.2 a b c sb ⟨v,av,ts v vt⟩
  have ff:=fn0_function_l K finite
  refine ⟨f,ff,?_,un⟩
  intro s sf sb
  obtain ⟨n,nw,sfn⟩:=(space s).mp sf
  obtain ⟨j,t,m,jt,nm,tfn⟩:=cof n nw
  have st:M.MemberSubset s t:=by
    intro v vs
    obtain ⟨a,an,b,bx,pair⟩:=(fn0_of_function_l K sfn).1 v vs
    have am:= (show M.IsOrdinal m from (stage jt).elim fun k ⟨kw,kt⟩=>by
      have eq:=tfn.2.1.eq Z.1 kt.2.1
      exact eq.symm▸(hw.isOrdinal K).mem kw).transitive n nm a an
    obtain ⟨c,_,ac⟩:=tfn.2.2 a am
    have bentry:Rd_entry_d a b f:=⟨v,pair,sb v vs⟩
    obtain ⟨u,au,ut⟩:=ac
    have centry:Rd_entry_d a c f:=⟨u,au,(un u).mpr ⟨j,t,jt,ut⟩⟩
    obtain rfl:=ff.1.2 a b c bentry centry
    obtain rfl:=kpair_unique_l M Z.1 pair au
    exact ut
  exact tree.2 t (sub t (hf.output_mem_of_pairMember jt)) s sf st

#print axioms zhu_split_path_union
end UltimateL.RouteCol
