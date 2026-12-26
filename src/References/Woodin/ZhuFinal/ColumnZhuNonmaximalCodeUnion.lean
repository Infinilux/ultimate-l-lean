import ColumnZhuMenuUnionProjection
import UltimateL_WoodinGHThetaRegular
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 6000000

/-- Local pointwise codes have no uniform syntax-choice assumption.
Only the actual seed and actual real-set family are indexed by ordinals;
their canonical strong systems and all trees are built in the same
principal model. -/
theorem vp_nonmaximal_code_union_projection {w R θ A₀ T₀ I FS FA CS CA Y o : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (sub0 : M.MemberSubset A₀ R) (seed : Seed (M:=M) A₀ R T₀) (all : ∀ x,La_d T₀ x)
    (Iθ : M.mem I θ) (empty : ∀ x,¬ M.mem x o)
    (det : ∀ γ,M.mem γ θ → OrdinalPullbackDetAt Z w γ R)
    (sf : M.IsSetFunctionFromTo J FS I CS) (af : M.IsSetFunctionFromTo J FA I CA)
    (source : ∀ i,M.mem i I → ∃ S A P,Rd_entry_d i S FS ∧ Rd_entry_d i A FA ∧
      (∀ a,M.mem a S → M.IsOrdinal a) ∧ (∀ a,M.mem a P → M.IsOrdinal a) ∧
      (¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R →
        RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x) ∧
      M.MemberSubset A R ∧ (∃ y,M.mem y A) ∧
      ∃ φ : Formula 1 2,φ.FreeClosed ∧ ∀ y,M.mem y R →
        (M.mem y A ↔ Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ)))
    (union : ∀ y,M.mem y Y ↔ ∃ i A,Rd_entry_d i A FA ∧ M.mem y A) :
    ∃ ρ,M.mem ρ θ ∧ GhOrdinaryProjection Z w ρ Y := by
  obtain ⟨t0,t1,t2,t3,t4,t5,tags⟩ := vp_six_tags (M:=M) real.1
  have systems i (ii : M.mem i I) :
      ∃ S A δ C B L z E T,Rd_entry_d i S FS ∧ Rd_entry_d i A FA ∧
        VpCanonOrdinalPacket Z w R S A t0 t1 t2 t3 t4 t5 δ C B L z E T ∧
        M.IsOrdinal δ ∧ M.mem δ θ ∧ M.mem z δ ∧ (∃ y,M.mem y A) ∧
        (∀ q k,Rd_entry_d q k T → ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m) ∧
        ∀ H σ,Fseq_space_d J w δ H → M.IsSetFunctionFromTo J σ H δ →
          ∀ y,M.mem y A → ∃ P' e,M.MemberSubset P' δ ∧ M.IsSetFunctionFromTo J e w P' ∧
          M.IsSetSurjectiveOnto J e w P' ∧
          (∀ h,M.mem h H → ∀ q,Rd_entry_d h q σ →
            (∀ t,VpRange h t → M.mem t P') → M.mem q P') ∧
          VpGameGood R A C B L z E T P' ∧ VpGameOutput C B L z E T P' y := by
    obtain ⟨S,A,P,is,ia,so,po,no,sub,non,φ,cl,pay⟩ := source i ii
    obtain ⟨δ,C,B,L,z,E,T,canon,od,dt,zd,digits,sys⟩ :=
      vp_canonical_ordinal_system Z real ad dc th empty tags so po no sub non φ cl pay
    exact ⟨S,A,δ,C,B,L,z,E,T,is,ia,canon,od,dt,zd,non,digits,sys⟩
  obtain ⟨F,CF,ff,read⟩ := vp_canon_family_exists Z (w:=w) (R:=R)
    (t0:=t0) (t1:=t1) (t2:=t2) (t3:=t3) (t4:=t4) (t5:=t5) sf af
    (fun i ii=>by
      obtain ⟨S,A,δ,C,B,L,z,E,T,is,ia,canon,_⟩ := systems i ii
      exact ⟨S,A,δ,C,B,L,z,E,T,is,ia,canon⟩)
  have ord i (ii : M.mem i I) : ∃ p δ t,Rd_entry_d i p F ∧ KPair_d M p δ t ∧ M.mem δ θ := by
    obtain ⟨S,A,δ,C,B,L,z,E,T,is,ia,canon,od,dt,_⟩ := systems i ii
    obtain ⟨t,tt⟩ := vp_tuple_exists Z C B L z E T
    obtain ⟨p,pt⟩ := J.total δ t
    exact ⟨p,δ,t,(read i ii p).mpr ⟨S,A,is,ia,δ,t,C,B,L,z,E,T,pt,tt,canon⟩,pt,dt⟩
  obtain ⟨D,df,dr⟩ := vp_canon_family_ordinal_graph Z ff ord
  obtain ⟨l,lt,bound⟩ := gh_theta_short_bound Z real sub0 seed all th Iθ df
  have lim := gh_theta_limit Z real th
  obtain ⟨ν,νt,Iν,lν⟩ : ∃ ν,M.mem ν θ ∧ M.mem I ν ∧ M.mem l ν := by
    rcases KP.ordinal_trichotomy_l K (th.1.mem Iθ) (th.1.mem lt) with eq|il|li
    · obtain ⟨ν,vt,iv⟩ := lim.2.2 I Iθ
      exact ⟨ν,vt,iv,eq ▸ iv⟩
    · obtain ⟨ν,vt,lv⟩ := lim.2.2 l lt
      exact ⟨ν,vt,(th.1.mem vt).transitive l lv I il,lv⟩
    · obtain ⟨ν,vt,iv⟩ := lim.2.2 I Iθ
      exact ⟨ν,vt,iv,(th.1.mem vt).transitive I iv l li⟩
  have η := th.1.mem νt
  have dν : M.mem o ν := by
    rcases KP.ordinal_trichotomy_l K (Structure.IsOrdinal.of_no_members empty) (η.mem Iν) with eq|oi|io
    · exact eq.symm ▸ Iν
    · exact η.transitive I Iν o oi
    · exact (empty I io).elim
  have rows i (ii : M.mem i I) : Nonempty (MenuComponent Z w R ν F FA i) := by
    obtain ⟨S,A,δ,C,B,L,z,E,T,is,ia,canon,od,dt,zd,non,digits,sys⟩ := systems i ii
    obtain ⟨t,tt⟩ := vp_tuple_exists Z C B L z E T
    obtain ⟨p,pt⟩ := J.total δ t
    have ip := (read i ii p).mpr ⟨S,A,is,ia,δ,t,C,B,L,z,E,T,pt,tt,canon⟩
    have id := (dr i δ).mpr ⟨ii,p,t,ip,pt⟩
    have δν := η.transitive l lν δ (bound i δ id)
    exact ⟨⟨A,δ,C,B,L,z,E,T,ia,⟨p,t,ip,pt,tt⟩,η.transitive.memberSubset δν,non,zd,digits,sys⟩⟩
  exact vp_menu_family_projection Z real th νt (det ν νt) ff af dν (η.transitive.memberSubset Iν) rows union

#print axioms vp_nonmaximal_code_union_projection
end UltimateL.RouteCol

