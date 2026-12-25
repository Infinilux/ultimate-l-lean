import UltimateL_Woodin44SectionProfiles
import UltimateL_Woodin44LeftmostProfileTree

/-! The exact structural meaning of the actual SectionHeight
comparison. A simulation relates roots, and matches each immediate
source child by an immediate target child; it need not be injective,
nor choose a global branch, nor preserve a numerical rank value. The
relation version needs no choice principle and is equivalent to the
literal wellfounded height inequality, not an approximation. -/
namespace UltimateL.Woodin44.SectionProfiles
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Pmax
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate RankSimulation / rankSimulation_m (X R Y S H) in M :=
  ⟪∀ a b, rd_entry0_sat_l(a,b,H) → a ∈ X ∧ b ∈ Y ∧
    ∀ c ∈ X, rd_entry0_sat_l(c,a,R) →
      ∃ d ∈ Y, rd_entry0_sat_l(d,b,S) ∧ rd_entry0_sat_l(c,d,H)⟫

include Z in
theorem rank_simulation_complete {X R Y S F G a b α β : M.Domain}
    (f : Wr_d I X R F) (g : Wr_d I Y S G)
    (ha : Rd_entry_d a α F) (hb : Rd_entry_d b β G)
    (le : α=β ∨ M.mem α β) :
    ∃ H, RankSimulation X R Y S H ∧ Rd_entry_d a b H := by
  obtainₛ U,un := ⟪X ∪ Y⟫
  obtainₛ H,_rel,read := ⟪u,v ∈ U | u ∈ X ∧ v ∈ Y ∧ ∃ i j,
    rd_entry0_sat_l(u,i,F) ∧ rd_entry0_sat_l(v,j,G) ∧ ((∀ t, t ∈ i ↔ t ∈ j) ∨ i ∈ j)⟫ using I
  have law u v : Rd_entry_d u v H ↔ M.mem u X ∧ M.mem v Y ∧
      ∃ i j, Rd_entry_d u i F ∧ Rd_entry_d v j G ∧ (i=j ∨ M.mem i j) := by
    refine (read u v).trans ⟨?_,?_⟩
    · rintro ⟨_,_,ux,vy,i,j,ui,vj,ij⟩
      exact ⟨ux,vy,i,j,ui,vj,ij.imp (Z.1.eq_of_same_members i j) id⟩
    · rintro ⟨ux,vy,i,j,ui,vj,ij⟩
      exact ⟨(un u).mpr (.inl ux),(un v).mpr (.inr vy),ux,vy,i,j,ui,vj,
        ij.imp (fun (e : i=j) => by subst j; exact fun _ => Iff.rfl) id⟩
  have root := (law a b).mpr ⟨(f.2.1 a).mpr ⟨α,ha⟩,(g.2.1 b).mpr ⟨β,hb⟩,α,β,ha,hb,le⟩
  refine ⟨H,?_,root⟩
  intro u v uv
  obtain ⟨uX,vY,i,j,ui,vj,ij⟩ := (law u v).mp uv
  refine ⟨uX,vY,fun c cX cu => ?_⟩
  obtain ⟨k,ck⟩ := (f.2.1 c).mp cX
  have ki := ((f.2.2 u i ui).2 k).mpr ⟨c,k,cX,cu,ck,.inl rfl⟩
  have kj : M.mem k j := ij.elim (fun eq => eq ▸ ki)
    (fun lt => (g.2.2 v j vj).1.transitive i lt k ki)
  obtain ⟨d,l,dY,dv,dl,kl⟩ := ((g.2.2 v j vj).2 k).mp kj
  exact ⟨d,dY,dv,(law c d).mpr ⟨cX,dY,k,l,ck,dl,kl⟩⟩

include Z in
/-- Every actual simulation forces the literal inequality. If it failed,
take a least bad source rank, not an externally chosen descending
sequence. The witness on the target side then gives a still smaller
bad source rank. -/
theorem rank_simulation_sound {X R Y S F G H a b α β : M.Domain}
    (f : Wr_d I X R F) (g : Wr_d I Y S G)
    (sim : RankSimulation X R Y S H)
    (root : Rd_entry_d a b H)
    (ha : Rd_entry_d a α F) (hb : Rd_entry_d b β G) :
    α=β ∨ M.mem α β := by
  rcases KP.ordinal_trichotomy_l K (f.2.2 a α ha).1 (g.2.2 b β hb).1 with eq|lt|gt
  · exact .inl eq
  · exact .inr lt
  · exfalso
    obtainₛ U,un := ⟪α ∪ {α}⟫
    obtainₛ Bad,read := ⟪i ∈ U | ∃ c d j, rd_entry0_sat_l(c,d,H) ∧
      rd_entry0_sat_l(c,i,F) ∧ rd_entry0_sat_l(d,j,G) ∧ j ∈ i⟫
    obtain ⟨i,iB,least⟩ := KP.mem_minimal_exists_d K ⟨α,(read α).mpr
      ⟨(un α).mpr (.inr rfl),a,b,β,root,ha,hb,gt⟩⟩
    obtain ⟨iU,c,d,j,cd,ci,dj,ji⟩ := (read i).mp iB
    obtain ⟨cX,dY,law⟩ := sim c d cd
    obtain ⟨c',k,c'X,c'c,c'k,jk⟩ := ((f.2.2 c i ci).2 j).mp ji
    obtain ⟨d',d'Y,d'd,c'd'⟩ := law c' c'X c'c
    obtain ⟨l,d'l⟩ := (g.2.1 d').mp d'Y
    have lj := ((g.2.2 d j dj).2 l).mpr ⟨d',l,d'Y,d'd,d'l,.inl rfl⟩
    have lk : M.mem l k := jk.elim (fun eq => eq ▸ lj)
      (fun lt => (f.2.2 c' k c'k).1.transitive j lt l lj)
    have ki := ((f.2.2 c i ci).2 k).mpr ⟨c',k,c'X,c'c,c'k,.inl rfl⟩
    have kU : M.mem k U := (un k).mpr (.inl (((un i).mp iU).elim
      (fun lt => (f.2.2 a α ha).1.transitive i lt k ki) (fun eq => eq ▸ ki)))
    exact least k ((read k).mpr ⟨kU,c',d',l,c'd',c'k,d'l,lk⟩) ki

include Z in
theorem rank_simulation_iff {X R Y S F G a b α β : M.Domain}
    (f : Wr_d I X R F) (g : Wr_d I Y S G)
    (ha : Rd_entry_d a α F) (hb : Rd_entry_d b β G) :
    α=β ∨ M.mem α β ↔ ∃ H, RankSimulation X R Y S H ∧ Rd_entry_d a b H :=
  ⟨rank_simulation_complete Z f g ha hb,fun ⟨_,sim,root⟩ => rank_simulation_sound Z f g sim root ha hb⟩

include Z in
/-- Leaf convention is exact: a rank value denotes zero if and only
if the node has no immediate predecessor in the child-to-parent
relation. This works also for the actual negative section. -/
theorem rank_zero_iff {X R F a α : M.Domain}
    (f : Wr_d I X R F) (ha : Rd_entry_d a α F) :
    (∀ i, ¬ M.mem i α) ↔ ∀ b, M.mem b X → ¬ Rd_entry_d b a R := by
  refine ⟨fun h b bx ba => ?_,fun h i ia => ?_⟩
  · obtain ⟨β,bβ⟩ := (f.2.1 b).mp bx
    exact h β (((f.2.2 a α ha).2 β).mpr ⟨b,β,bx,ba,bβ,.inl rfl⟩)
  · obtain ⟨b,β,bx,ba,_,_⟩ := ((f.2.2 a α ha).2 i).mp ia
    exact h b bx ba

include Z in
/-- For two legitimate source nodes in the actual negative section,
the rank comparison given by SectionHeight is an actual root
simulation on that very section (no changed tree). A root outside
the section has no height read, and this theorem does not identify
a missing rank with zero. -/
theorem section_height_compare_iff {w Q T y G a b α β : M.Domain}
    (height : SectionHeight Z w Q T y G)
    (ha : Rd_entry_d a α G) (hb : Rd_entry_d b β G) :
    α=β ∨ M.mem α β ↔ ∃ C D H, Mh_section_d w Q T y C ∧ Edge_d I w C D ∧
      Wr_d I C D G ∧ RankSimulation C D C D H ∧ Rd_entry_d a b H := by
  constructor
  · intro le
    obtain ⟨C,D,sec,edge,wr⟩ := height
    obtain ⟨H,sim,root⟩ := rank_simulation_complete Z wr wr ha hb le
    exact ⟨C,D,H,sec,edge,wr,sim,root⟩
  · rintro ⟨C,D,H,_,_,wr,sim,root⟩
    exact rank_simulation_sound Z wr wr sim root ha hb

#print axioms rank_simulation_iff
#print axioms rank_zero_iff
#print axioms section_height_compare_iff
end UltimateL.Woodin44.SectionProfiles
