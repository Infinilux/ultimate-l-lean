import PresentedHartogsSuccessor
import UltimateL_WoodinGHCountableUnion
namespace UltimateL.RouteUniform
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2000000

set_predicate CountableNormPacket / countableNormPacket_m (w R θ S i p) in M using Z, Z.1, J :=
  ⟪∃ η F Y, rd_entry0_sat_l(i,η,S) ∧ kpair0_sat_l(p,F,Y) ∧
    Formula.satisfies_isFunctionFromTo_iff(F,R,η) ∧
    (∀ a ∈ η, ∃ x ∈ R, rd_entry0_sat_l(x,a,F)) ∧ GhPresented(w,R,θ,Y) ∧
    ∀ t ∈ R, ∀ x ∈ R, ∀ y ∈ R, GhSplit(w,t,x,y) → (t ∈ Y ↔ GhRankLt(η,F,x,y))⟫

structure CountableNorms (w R θ S N : M.Domain):Prop where
  fn:M.IsSetFunction J N
  domain:∀ i,M.mem i w↔∃ p,Rd_entry_d i p N
  read:∀ i p,Rd_entry_d i p N→CountableNormPacket Z w R θ S i p

theorem countable_norm_select {w R θ κ S:M.Domain}
    (real:Baire_d J w R) (dc:Dc_d J w)
    (sf:M.IsSetFunctionFromTo J S w κ)
    (each:∀ i a,Rd_entry_d i a S→GhPresentedNorm Z w R θ a) :
    ∃ N,CountableNorms Z w R θ S N := by
  let φ : BinarySchema 4 := ⟨closedₛ countableNormPacket_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [w,R,θ,S].get i,fun _ => w⟩
  have sat i p : φ.denote ρ i p ↔ CountableNormPacket Z w R θ S i p := by
    simp only [φ,schema_read,countableNormPacket_sat_l Z]
    rfl
  obtain ⟨C,N,nf,cert⟩:=gh_countable_collect Z real.1 dc φ ρ (by
    intro i iw
    obtain ⟨a,_,ia⟩:=sf.2.2 i iw
    obtain ⟨F,Y,ff,fo,yp,yr⟩:=each i a ia
    obtain ⟨p,fp⟩:=J.total F Y
    exact ⟨p,(sat i p).mpr ⟨a,F,Y,ia,fp,ff,fo,yp,yr⟩⟩)
  have nf':=fn0_function_l K nf
  refine ⟨N,nf'.1,?_,fun i p ip=>(sat i p).mp (cert i p ip)⟩
  intro i
  exact ⟨fun iw=>by obtain ⟨p,_,ip⟩:=nf'.2.2 i iw;exact ⟨p,ip⟩,
    fun ⟨p,ip⟩=>nf'.input_mem_of_pairMember ip⟩

#print axioms countable_norm_select
end UltimateL.RouteUniform
