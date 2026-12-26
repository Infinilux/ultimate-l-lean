import UBFixedPresentedConstructibleRead
import UltimateL_WoodinGHPresentedNorm
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2800000
attribute [local irreducible] vpConstructibleGraph

/-- Fix an actual, possibly uncountable ordinal seed p⊆κ below a
presented cardinal η. Its constructible membership query on an
actual real y and an arbitrary valid raw HC name is presented.
This is a genuine real pointclass theorem consuming a true
presented ordinal norm, not an assumption about arbitrary
uncountable oracle formulas. -/
theorem vp_presented_seed_HC_member_test {w R θ η κ z f g p:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (ze:∀u,¬M.mem u z) (zw:M.mem z w) (idx:Kc_index_d I w f g)
    (kc:M.IsInfiniteCardinal I w κ) (card:M.IsCardinal I η) (ke:M.mem κ η) (we:M.mem w η)
    (ps:M.MemberSubset p κ) (norm:GhPresentedNorm Z w R θ η) :
    GhBinaryTest Z w R θ (fun y b=>∃a,Kh_counted_d w a∧Kh_name_d w z f g b a∧∃S,Seed (M:=M) p y S∧La_d S a) := by
  obtain ⟨F,Y,fn,fo,pres,test⟩:=norm
  obtain ⟨l,r,coord,spl⟩:=gh_coordinates_split Z real
  have cmp:GhBinaryTest Z w R θ (GhRankLt (M:=M) η F):=by
    apply gh_pc_binary Z real ad dc th coord
    refine ⟨Y,pres,fun t tf=>?_⟩
    exact test t ((real.2 t).mpr (fn0_function_l K tf)) (l t) ((real.2 _).mpr (fn0_function_l K (coord.1.2.2 t tf)))
      (r t) ((real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 t tf))) (spl t tf)
  have ord:=card.1
  have eq:GhBinaryTest Z w R θ (VpRankEq (M:=M) F):=vp_rank_eq_test Z real ad dc th ord fn @cmp
  obtain ⟨P,X,L,prod,pow,lf,lo,bits⟩:=vp_presented_universal_relations Z real ad dc th ord ⟨w,we⟩ fn fo @cmp
  have sub:M.MemberSubset w η:=ord.transitive.memberSubset we
  obtain ⟨c,cr,deck⟩:=vp_presented_nat_deck Z real dc idx fn fo sub
  have ysub:M.MemberSubset Y R:=by
    obtain ⟨_,_,_,_,_,_,rd⟩:=pres
    exact fun x xy=>((rd x).mp xy).1
  have dr:VpTernaryTest Z w R θ (VpRawDiagRows (M:=M) w f g c):=vp_raw_rows_pointclass Z real ad dc th ze zw idx ysub pres cr false
  have er:VpTernaryTest Z w R θ (VpRawEdgeRows (M:=M) w f g c):=vp_raw_rows_pointclass Z real ad dc th ze zw idx ysub pres cr true
  have diag:GhBinaryTest Z w R θ (fun p d=>VpRawGraphPin (M:=M) w R f g c F L p d false):=vp_raw_graph_pin_pointclass Z real ad dc th @bits false (vp_raw_rel_bit_pointclass Z real ad dc th @eq false @dr)
  have edge:GhBinaryTest Z w R θ (fun p d=>VpRawGraphPin (M:=M) w R f g c F L p d true):=vp_raw_graph_pin_pointclass Z real ad dc th @bits true (vp_raw_rel_bit_pointclass Z real ad dc th @eq true @er)
  obtain ⟨C,ci⟩:=KP.exists_insert K κ p
  have ct:M.TransitiveSet C:=by
    intro x xc a ax
    exact (ci a).mpr (.inl (((ci x).mp xc).elim (fun xκ=>kc.1.1.transitive x xκ a ax) (fun eq=>ps a (eq ▸ ax))))
  have sizκ:M.CardinalLessOrEqual I C κ:=ZF.infinite_insert_l I Z real.1 kc (ZF.exists_inclusionInjection Z I (fun _ h=>h)) ci
  obtain ⟨k,ki⟩:=sizκ
  obtain ⟨j,ji⟩:=ZF.exists_inclusionInjection Z I (ord.transitive.memberSubset ke)
  obtain ⟨D,E,B,G,h,dx,ex,mod⟩:=vp_diagram_exists Z prod pow ct (ZF.exists_compositionInjection Z I ki ji)
  obtain ⟨i,ib,ip⟩:=mod.2.2.onto p ((ci p).mpr (.inr rfl))
  obtain ⟨s,sr,si⟩:=fo i ((mod.1 i).mp ib).1
  obtain ⟨d,dr,de⟩:=lo D dx
  obtain ⟨e,er,ee⟩:=lo E ex
  obtain ⟨zero,zr,zz⟩:=fo z (sub z zw)
  have raw:GhBinaryTest Z w R θ (fun y a=>VpRawTwoChart (M:=M) w R f g c F L vpConstructibleGraph s d e zero y a):=vp_raw_two_chart_pinned_pc Z real ad dc th @eq @bits @diag @edge vpConstructibleGraph sr dr er zr
  have pin:GhBinaryTest Z w R θ (fun p y=>Kh_name_d w z f g p y):=vp_raw_literal_real_pc Z real ad dc th ze zw idx pres
  have valid:=vp_raw_valid_pc Z real ad dc th ze zw idx pres
  let body (v:Fin 3→M.Domain):Prop:=Kh_name_d w z f g (v 0) (v 1)∧
    (∃a,Kh_counted_d w a∧Kh_name_d w z f g (v 2) a)∧VpRawTwoChart w R f g c F L vpConstructibleGraph s d e zero (v 0) (v 2)
  have pc:VpNameTest Z w R θ body := by
    intro v names
    exact gh_pc_and Z real ad dc th (pin (names 0) (names 1)) (gh_pc_and Z real ad dc th
      (valid (fun t _=>v t 2) (fun _=>names 2)) (raw (names 0) (names 2)))
  have pc':=vp_name_ex Z real ad dc th pc
  have target:VpNameTest Z w R θ (fun v:Fin 2→M.Domain=>∃a,Kh_counted_d w a∧Kh_name_d w z f g (v 1) a∧∃S,Seed (M:=M) p (v 0) S∧La_d S a) := by
    apply vp_name_congr Z real pc'
    intro v vr
    change (∃py,M.mem py R∧Kh_name_d w z f g py (v 0)∧(∃a,Kh_counted_d w a∧Kh_name_d w z f g (v 1) a)∧
      VpRawTwoChart w R f g c F L vpConstructibleGraph s d e zero py (v 1))↔_
    constructor
    · rintro ⟨py,pyr,yn,⟨a,ac,an⟩,yes⟩
      exact ⟨a,ac,an,(vp_constructible_two_raw_read Z real idx kc card ke we ps ze prod pow fn fo lf lo deck mod ip si de ee zz
        (vr 0) pyr (vr 1) yn an).mp yes⟩
    · rintro ⟨a,ac,an,hit⟩
      obtain ⟨py,pyr,yn⟩:=counted_real_name_exists Z real zw idx (vr 0)
      exact ⟨py,pyr,yn,⟨a,ac,an⟩,(vp_constructible_two_raw_read Z real idx kc card ke we ps ze prod pow fn fo lf lo deck mod ip si de ee zz
        (vr 0) pyr (vr 1) yn an).mpr hit⟩
  intro y a yn an
  exact target (fun x i=>[y x,a x].get i) (Fin.cases yn (Fin.cases an (fun i=>i.elim0)))

#print axioms vp_presented_seed_HC_member_test
end UltimateL.RouteCol
