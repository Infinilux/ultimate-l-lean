import UltimateL_WoodinGHOptimalLetters

/-! Realizable minimal stages of every internal finite length. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w N H D β I p W F G t u i j : M.Domain}
    (hw : M.IsOmega w) (idx : Fseq_space_d J w w I)
    (enum : GhEnumeration (M := M) w N)
    (ob : M.IsOrdinal β) (op : M.IsOrdinal p)
    (bij : M.IsSetBijectionFromTo J H D β)
    (ok : ∀ F t, Rd_entry_d F t W → Fn0_d I D F ∧ Fn0_d w p t)

include Z in
theorem gh_ordinal_min_sub {B Y a b : M.Domain} (ord : M.IsOrdinal B)
    (ab : M.mem a B) (bb : M.mem b B) (m : ∀ c, M.mem c Y → ¬ M.mem c a) (by' : M.mem b Y) :
    M.MemberSubset a b := by
  rcases KP.ordinal_trichotomy_l K (ord.mem ab) (ord.mem bb) with rfl|h|h
  · exact fun _ k => k
  · exact (ord.mem bb).transitive.memberSubset h
  · exact (m b by' h).elim

include idx enum ob op bij ok hw in
set_option maxHeartbeats 900000 in
theorem gh_optimal_stages (ne : ∃ F t, Rd_entry_d F t W) :
    ∀ i, M.mem i w → ∃ F t, GhOptimal (M := M) W N H i F t := by
  apply hw.induction (fun i => ∃ F t, GhOptimal (M := M) W N H i F t)
  · obtainₛ B,r := ⟪i ∈ w | ∃ F t, GhOptimal(W,N,H,i,F,t)⟫
    exact ⟨B,r⟩
  · intro i empty
    obtain ⟨F,t,ft⟩ := ne
    exact ⟨F,t,ft,fun j ji => (empty j ji).elim⟩
  · rintro i iw ⟨F,t,best⟩ j suc
    have oi := (hw.isOrdinal K).mem iw
    obtainₛ B,r := ⟪b ∈ β | ∃ G u a, GhOptimal(W,N,H,i,G,u) ∧ GhLetter(N,H,G,u,i,b,a)⟫
    obtain ⟨b,a,bb,_,h⟩ := gh_letter Z idx enum bij ok best.1 iw
    obtain ⟨d,db,min⟩ := KP.mem_minimal_exists_d K ⟨b,(r b).mpr ⟨bb,F,t,a,best,h⟩⟩
    obtain ⟨dβ,G,u,c,good,k⟩ := (r d).mp db
    obtainₛ A,s := ⟪a ∈ p | ∃ G u, GhOptimal(W,N,H,i,G,u) ∧ GhLetter(N,H,G,u,i,d,a)⟫
    have ic := k.choose_spec.choose_spec.2.2.2
    obtain ⟨l,la,least⟩ := KP.mem_minimal_exists_d K
      ⟨c,(s c).mpr ⟨((ok G u good.1).2.bound_l ic).2,G,u,good,k⟩⟩
    obtain ⟨lp,U,v,front,uv⟩ := (s l).mp la
    refine ⟨U,v,front.1,?_⟩
    intro n nj L y ly past e f g q step alt
    rcases (suc n).mp nj with ni|eq
    · exact front.2 n ni L y ly past e f g q step alt
    have same := Z.1.eq_of_same_members n i eq
    subst n
    obtain ⟨rfl,rfl⟩ := gh_letter_unique Z enum bij ok front.1 uv step
    have other := gh_optimal_move oi front ly past
    have ug := alt.choose_spec.choose_spec.2.2.1
    have iq := alt.choose_spec.choose_spec.2.2.2
    have gb := ((fn0_of_function_l K bij.1.1).bound_l ug).2
    refine ⟨gh_ordinal_min_sub Z ob dβ gb min ((r g).mpr ⟨gb,L,y,q,other,alt⟩),?_⟩
    intro eq
    subst g
    have qp := ((ok L y ly).2.bound_l iq).2
    exact gh_ordinal_min_sub Z op lp qp least ((s q).mpr ⟨qp,L,y,other,alt⟩)

#print axioms gh_ordinal_min_sub
#print axioms gh_optimal_stages
end UltimateL.Intro.RankMarker
