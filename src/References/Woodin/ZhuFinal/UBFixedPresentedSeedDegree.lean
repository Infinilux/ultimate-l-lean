import UBFixedPresentedSeedMember
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree UltimateL.RouteUniform
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1500000

/-- Relative constructibility degree of an arbitrary lower ordinal
seed under a presented cardinal is itself a true presented binary
test on literal old reals. -/
theorem vp_presented_seed_degree_test {w R θ η κ z f g p:M.Domain}
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w) (th:Theta I R θ)
    (ze:∀u,¬M.mem u z) (zw:M.mem z w) (idx:Kc_index_d I w f g)
    (kc:M.IsInfiniteCardinal I w κ) (card:M.IsCardinal I η) (ke:M.mem κ η) (we:M.mem w η)
    (ps:M.MemberSubset p κ) (norm:GhPresentedNorm Z w R θ η) :
    GhBinaryTest Z w R θ (RelLe (M:=M) p) := by
  have old:GhBinaryTest Z w R θ (fun y b=>∃a,Kh_counted_d w a∧Kh_name_d w z f g b a∧∃S,Seed (M:=M) p y S∧La_d S a):=
    vp_presented_seed_HC_member_test Z real ad dc th ze zw idx kc card ke we ps norm
  obtain ⟨F,Y,_,_,pres,_⟩:=norm
  have pin:GhBinaryTest Z w R θ (fun b x=>Kh_name_d w z f g b x):=vp_raw_literal_real_pc Z real ad dc th ze zw idx pres
  let body (v:Fin 3→M.Domain):Prop:=Kh_name_d w z f g (v 0) (v 1)∧∃a,Kh_counted_d w a∧Kh_name_d w z f g (v 0) a∧∃S,Seed (M:=M) p (v 2) S∧La_d S a
  have pc:VpNameTest Z w R θ body:=by
    intro v names
    exact gh_pc_and Z real ad dc th (pin (names 0) (names 1)) (old (names 2) (names 0))
  have target:VpNameTest Z w R θ (fun v:Fin 2→M.Domain=>RelLe p (v 0) (v 1)):=by
    apply vp_name_congr Z real (vp_name_ex Z real ad dc th pc)
    intro v vr
    obtain ⟨S,seed⟩:=seed_exists Z p (v 1)
    constructor
    · rintro ⟨b,br,nm,a,_,nm',S',seed',la⟩
      obtain rfl:=hc_decode_unique Z real.1 idx (fn0_of_function_l K ((real.2 b).mp br)) nm nm'
      exact (rel_le_seed Z seed').mpr la
    · intro le
      obtain ⟨b,br,nm⟩:=counted_real_name_exists Z real zw idx (vr 0)
      exact ⟨b,br,nm,v 0,actual_real_hc_zf Z real.1 (fn0_of_function_l K ((real.2 _).mp (vr 0))),nm,S,seed,(rel_le_seed Z seed).mp le⟩
  intro x y xn yn
  exact target (fun t i=>[x t,y t].get i) (Fin.cases xn (Fin.cases yn (fun i=>i.elim0)))

#print axioms vp_presented_seed_degree_test
end UltimateL.RouteCol
