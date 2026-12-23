import UltimateL_WoodinGHJensenBelowExit
import UltimateL_WoodinGHVoteRootCoherence
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G N κ η p q x y : M.Domain}

/- Only incoming edges to the particular target T are needed. One
does not need a presentation of its ambient layer, the names inside T,
or their equality. Projection of the edges retrieves the exact domain. -/
def GhEdgesInto (D T p q : M.Domain) : Prop :=
  ∃ x y, Rd_entry_d p x D ∧ Rd_entry_d q y D ∧ M.mem x y ∧ M.mem y T

include Z in
theorem gh_limit_upper_neighbors (level : Ja_d (M:=M) S β T) (lim : M.IsLimitOrdinal β) :
    ∀ x, M.mem x T → ∃ y, M.mem y T ∧ M.mem x y := by
  intro x xt
  let zk := ZF.models_kpi_l Z
  obtain ⟨i,ib,U,iu,xu⟩ := (Relative.ja_limit_l S zk lim level.2 x).mp xt
  exact ⟨U,Relative.ja_mem_l S zk ib iu level.2,xu⟩

include real ad dc th in
theorem gh_pc_domain_from_root_edges
    (tr : M.TransitiveSet T)
    (upper : ∀ x, M.mem x T → ∃ y, M.mem y T ∧ M.mem x y)
    (onto : M.IsSetSurjectiveOnto J D R T)
    (edge : GhBinaryTest Z w R θ (GhEdgesInto (M:=M) D T)) :
    GhPointclass Z w R θ (fun p => ∃ x, Rd_entry_d p x D ∧ M.mem x T) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body:=GhEdgesInto (M:=M) D T) (edge co.1 co.2.1))
  intro p _
  constructor
  · rintro ⟨q,_,x,y,px,_,xy,yt⟩
    exact ⟨x,px,tr _ yt _ xy⟩
  · rintro ⟨x,px,xt⟩
    obtain ⟨y,yt,xy⟩ := upper x xt
    obtain ⟨q,qr,qy⟩ := onto y yt
    exact ⟨q,qr,x,y,px,qy,xy,yt⟩

include real ad dc th idx in
set_option maxHeartbeats 1500000 in
theorem gh_native_of_root_edges
    (tr : M.TransitiveSet T)
    (upper : ∀ x, M.mem x T → ∃ y, M.mem y T ∧ M.mem x y)
    (single : ∀ p x y, Rd_entry_d p x D → Rd_entry_d p y D → x=y)
    (onto : M.IsSetSurjectiveOnto J D R T)
    (inside : M.MemberSubset R T)
    (mark : ∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x D)
    (edge : GhBinaryTest Z w R θ (GhEdgesInto (M:=M) D T)) :
    GhNativeCarrier Z w R θ f g T := by
  obtainₛ W,un := ⟪R ∪ T⟫
  obtainₛ G,_rel,gr := ⟪p,x∈W | p ∈ R ∧ x ∈ T ∧ rd_entry0_sat_l(p,x,D)⟫ using J
  have law p x : Rd_entry_d p x G ↔ M.mem p R ∧ M.mem x T ∧ Rd_entry_d p x D :=
    (gr _ _).trans ⟨fun h => h.2.2,fun h => ⟨(un _).mpr (.inl h.1),(un _).mpr (.inr h.2.1),h⟩⟩
  have bound p x (px : Rd_entry_d p x G) : M.mem p R ∧ M.mem x T :=
    ⟨((law _ _).mp px).1,((law _ _).mp px).2.1⟩
  have old p x (px : Rd_entry_d p x G) := ((law p x).mp px).2.2
  have go : M.IsSetSurjectiveOnto J G R T := by
    intro x xt
    obtain ⟨p,pr,px⟩ := onto x xt
    exact ⟨p,pr,(law _ _).mpr ⟨pr,xt,px⟩⟩
  have mk x a (xr : M.mem x R) (xa : GhCodePair w f g x f a) :=
    (law a x).mpr ⟨(real.2 _).mpr (fn0_function_l K xa.1),inside x xr,mark _ _ xr xa⟩
  apply gh_flat_total_carrier Z real ad dc th idx tr bound
    (fun p x y px py => single _ _ _ (old _ _ px) (old _ _ py)) go mk
  · apply gh_pc_congr Z (gh_pc_domain_from_root_edges Z real ad dc th tr upper onto @edge)
    intro p pf
    exact ⟨fun ⟨x,px,xt⟩ => ⟨x,(law _ _).mpr ⟨(real.2 _).mpr (fn0_function_l K pf),xt,px⟩⟩,
      fun ⟨x,px⟩ => ⟨x,old _ _ px,(bound _ _ px).2⟩⟩
  · intro p q pn qn
    apply gh_pc_congr Z (edge pn qn)
    intro x xf
    constructor
    · rintro ⟨u,v,pu,qv,uv,vt⟩
      exact ⟨u,v,(law _ _).mpr ⟨(real.2 _).mpr (fn0_function_l K (pn.2.2 _ xf)),tr _ vt _ uv,pu⟩,
        (law _ _).mpr ⟨(real.2 _).mpr (fn0_function_l K (qn.2.2 _ xf)),vt,qv⟩,uv⟩
    · rintro ⟨u,v,pu,qv,uv⟩
      exact ⟨u,v,old _ _ pu,old _ _ qv,uv,(bound _ _ qv).2⟩

include real ad dc th idx in
theorem gh_original_decoder_of_root_edges
    (xr : M.mem x R) (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (tr : M.TransitiveSet T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (root : GhNativeRootDecoder (M:=M) T x decode)
    (single : ∀ p u v, Rd_entry_d p u D → Rd_entry_d p v D → u=v)
    (onto : M.IsSetSurjectiveOnto J D R T)
    (mark : ∀ u a, M.mem u R → GhCodePair w f g u f a → Rd_entry_d a u D)
    (edge : GhBinaryTest Z w R θ (GhEdgesInto (M:=M) D T)) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  obtain ⟨β,lim,lev,_⟩ := gh_ready_limit Z tr st ready
  have inside : M.MemberSubset R T := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tr R (tr S st R (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))))
  obtain ⟨E,P,H,pres,wc,rd,actual,lit⟩ := gh_native_of_root_edges Z real ad dc th idx tr
    (gh_limit_upper_neighbors Z lev lim) single onto inside mark @edge
  have er : M.MemberSubset E R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := pres
    exact fun c ce => ((law c).mp ce).1
  exact ⟨decode,decode_closed,E,gh_trace_of_native_decoder_data Z real dc idx xr er decode decode_closed
    ⟨P,T,H,A,S,wc,rd,actual,lit,ar,seed,⟨st,ready⟩,root⟩,pres⟩

#print axioms gh_native_of_root_edges
#print axioms gh_original_decoder_of_root_edges
end UltimateL.Intro.RankMarker
