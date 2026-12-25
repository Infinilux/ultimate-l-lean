import UltimateL_WoodinGHKWPrikryDecide

/-! Arbitrarily long stems are dense for the actual Koellner--Woodin
order.  The induction and the dense sets are internal, so the result
also applies at nonstandard i in the old omega. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w D U S E P O : M.Domain} (f : GhKWFrame Z w D U S E P O)
set_option maxHeartbeats 2600000
include f

private theorem fill_slot {p s F i n : M.Domain} (pp : M.mem p P)
    (pair : KPair_d M p s F) (ss : M.mem s S) (ff : Fn0_d S U F)
    (sf : M.IsSetFunctionFromTo J s n D) (nw : M.mem n w) (iw : M.mem i w)
    (sub : M.MemberSubset i n) :
    ∃ q, M.mem q P ∧ Rd_entry_d q p O ∧
      ∃ t G d, KPair_d M q t G ∧ Rd_entry_d i d t := by
  by_cases low : M.mem i n
  · obtain ⟨d,_,id'⟩ := sf.2.2 i low
    exact ⟨p,pp,f.preorder.refl p pp,s,F,d,pair,id'⟩
  have ow := f.omega.isOrdinal K
  obtain rfl : i=n := by
    rcases KP.ordinal_trichotomy_l K (ow.mem iw) (ow.mem nw) with eq|lt|gt
    · exact eq
    · exact (low lt).elim
    · exact (KP.mem_irrefl_d K n (sub n gt)).elim
  obtain ⟨B,bu,sb⟩ := ff.2.1 s ss
  obtain ⟨d,db⟩ := f.filter.2.1 B bu
  obtain ⟨t,ts,end'⟩ := gh_kw_child_on Z f ss (f.filter.1.1 B bu d db)
  obtain ⟨q,tq⟩ := J.total t F
  have qp := gh_kw_pair_member Z f ts ff tq
  have below := gh_kw_below_pair Z f pair tq pp qp (gh_kw_append_permitted Z ff sb db end')
    (gh_kw_thins_refl Z ff)
  have dom : M.IsDomainOf J i s := fun x => ⟨fun h => by
    obtain ⟨d,_,xd⟩ := sf.2.2 x h
    exact ⟨d,xd⟩,fun ⟨_,xd⟩ => sf.input_mem_of_pairMember xd⟩
  exact ⟨q,qp,below.2.2,t,F,d,tq,(end'.entries_l J Z.1 dom _ _).mpr (.inr ⟨rfl,rfl⟩)⟩

theorem gh_kw_longer : ∀ i, M.mem i w → ∀ p, M.mem p P →
    ∃ q, M.mem q P ∧ Rd_entry_d q p O ∧
      ∃ t G d, KPair_d M q t G ∧ Rd_entry_d i d t := by
  apply f.omega.induction (fun i => ∀ p, M.mem p P →
    ∃ q, M.mem q P ∧ Rd_entry_d q p O ∧ ∃ t G d, KPair_d M q t G ∧ Rd_entry_d i d t)
  · obtainₛ W,read := ⟪i ∈ w | ∀ p ∈ P, ∃ q ∈ P, rd_entry0_sat_l(q,p,O) ∧
      ∃ t G d, kpair0_sat_l(q,t,G) ∧ rd_entry0_sat_l(i,d,t)⟫
    exact ⟨W,read⟩
  · intro i empty p pp
    obtain ⟨s,ss,F,fe,pair⟩ := (f.cond p).mp pp
    obtain ⟨n,nw,sf⟩ := (f.word s).mp ss
    obtain ⟨z,ez,zw⟩ := f.omega.1.1
    have iz := Z.1.eq_of_same_members i z (fun a => ⟨fun h => (empty a h).elim,fun h => (ez a h).elim⟩)
    exact fill_slot Z f pp pair ss (fn0_of_function_l K ((f.upper F).mp fe)) sf nw
      (iz.symm ▸ zw) (fun a h => (empty a h).elim)
  · intro i iw ih m suc p pp
    obtain ⟨q,qp,pq,t,G,d,pair,id'⟩ := ih p pp
    obtain ⟨s,ss,F,fe,qf⟩ := (f.cond q).mp qp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M qf pair
    obtain ⟨n,nw,sf⟩ := (f.word s).mp ss
    have inn := sf.input_mem_of_pairMember id'
    have sub : M.MemberSubset m n := by
      intro a am
      rcases (suc a).mp am with ai|eq
      · exact ((f.omega.isOrdinal K).mem nw).transitive i inn a ai
      · exact (Z.1.eq_of_same_members a i eq).symm ▸ inn
    obtain ⟨j,ij,jw⟩ := f.omega.1.2 i iw
    have mj := Z.1.eq_of_same_members m j (fun z => (suc z).trans (ij z).symm)
    obtain ⟨r,rp,rq,long⟩ := fill_slot Z f qp pair ss (fn0_of_function_l K ((f.upper F).mp fe))
      sf nw (mj.symm ▸ jw) sub
    exact ⟨r,rp,f.preorder.trans r q p rp qp pp rq pq,long⟩

theorem gh_kw_generic_coordinate {G : M.Domain → Prop} (gen : Generic_d M P O P G)
    {i : M.Domain} (iw : M.mem i w) :
    ∃ p, G p ∧ ∃ t F d, KPair_d M p t F ∧ Rd_entry_d i d t := by
  obtainₛ W,read := ⟪p ∈ P | ∃ t F d, kpair0_sat_l(p,t,F) ∧ rd_entry0_sat_l(i,d,t)⟫
  obtain ⟨b,bg⟩ := gen.inhabited
  have dense : Dense_d M P O P (fun p => M.mem p W) b := by
    intro p pb
    obtain ⟨q,qp,ord,hit⟩ := gh_kw_longer Z f i iw p pb.1
    exact ⟨q,⟨qp,fun eq => KP.mem_irrefl_d K P (eq ▸ qp),ord⟩,(read q).mpr ⟨qp,hit⟩⟩
  obtain ⟨p,pg,pw⟩ := gen.meets b bg W dense
  exact ⟨p,pg,((read p).mp pw).2⟩

#print axioms gh_kw_longer
#print axioms gh_kw_generic_coordinate
end UltimateL.Intro.RankMarker
