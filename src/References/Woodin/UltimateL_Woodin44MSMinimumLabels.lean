import UltimateL_Woodin44MSCandidateReturn
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplementTree

/-! Specific to the actual Martin--Steel complement source: its
full solutions of the ordinal label constraints are closed under
coordinatewise minimum. This strengthens a lex-minimum read but
does not, by itself, return a high-chart label comparison to N. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

include Z in
/-- The actual quotient chart makes the lifted parent ordinal proper;
lowering the child label preserves the strict inequality. -/
theorem ms_child_label_lower {w P θ Pool C J U V a b b' : M.Domain}
    (charts : Rq_pool_quotients_d Z w P θ Pool C J)
    (st : Rq_label_step_d θ J U V a b)
    (le : b'=b ∨ M.mem b' b) :
    Rq_label_step_d θ J U V a b' := by
  rcases le with rfl|lt
  · exact st
  · obtain ⟨c,d,X,Y,G,H,δ,γ,q,r,t,z,uc,vd,cq,dr,tf,law,lift,bz⟩ := st
    obtain ⟨_,Y',H',γ',r',_,dr',_,_,quot⟩ := charts.row V d vd
    obtain ⟨eY,eH,eγ,er⟩ := dr'.unique_l dr
    subst Y' H' γ' r'
    have lift0 := lift
    obtain ⟨_,g,_,gz,_⟩ := lift0
    have zo := quot.ordinal.mem (quot.function.output_mem_of_pairMember gz)
    exact ⟨c,d,X,Y,G,H,δ,γ,q,r,t,z,uc,vd,cq,dr,tf,law,lift,zo.transitive b bz b' lt⟩

set_predicate MSSolution / msSolution_m (w P Q T Pool e θ J Λ x f) in M :=
  ⟪Fn0_d(w,Λ,f) ∧ Rq_checks_d(w,P,Q,T,Pool,e,θ,J,w,x,f)⟫

set_predicate MSMinimumAt / msMinimumAt_m (w P Q T Pool e θ J Λ x i a) in M :=
  ⟪(∃ f, MSSolution(w,P,Q,T,Pool,e,θ,J,Λ,x,f) ∧ rd_entry0_sat_l(i,a,f)) ∧
    ∀ b ∈ a, ¬∃ f, MSSolution(w,P,Q,T,Pool,e,θ,J,Λ,x,f) ∧ rd_entry0_sat_l(i,b,f)⟫

include Z in
/-- One actual function attains the minimum of each coordinate among
all complete solutions; the witnesses attaining individual minima
need not form a selected sequence. At a parent use one attaining
solution and lower its child value to the already defined minimum. -/
theorem actual_ms_coordinate_minimum {w P Q T Pool e θ C J Λ x : M.Domain}
    (charts : Rq_pool_quotients_d Z w P θ Pool C J) (ord : M.IsOrdinal Λ)
    (sol : ∃ f, MSSolution w P Q T Pool e θ J Λ x f) :
    ∃ f, MSSolution w P Q T Pool e θ J Λ x f ∧
      ∀ i a, Rd_entry_d i a f → MSMinimumAt w P Q T Pool e θ J Λ x i a := by
  obtain ⟨f₀,base⟩ := sol
  obtainₛ (point) F,fn,rd := ⟪i ∈ w ↦ a ∈ Λ | MSMinimumAt(w,P,Q,T,Pool,e,θ,J,Λ,x,i,a)⟫ using I
  case value =>
    intro i iw
    obtain ⟨a,aΛ,ia⟩ := base.1.2.1 i iw
    obtainₛ S,read := ⟪b ∈ Λ | ∃ f, MSSolution(w,P,Q,T,Pool,e,θ,J,Λ,x,f) ∧ rd_entry0_sat_l(i,b,f)⟫
    obtain ⟨b,bS,least⟩ := KP.mem_minimal_exists_d K ⟨a,(read a).mpr ⟨aΛ,f₀,base,ia⟩⟩
    obtain ⟨bΛ,attain⟩ := (read b).mp bS
    have good : MSMinimumAt w P Q T Pool e θ J Λ x i b :=
      ⟨attain,fun u ub ua => least u ((read u).mpr ⟨ord.transitive b bΛ u ub,ua⟩) ub⟩
    refine ⟨b,bΛ,good,fun c cg => ?_⟩
    obtain ⟨f,fs,ic⟩ := cg.1
    have cΛ := (fs.1.bound_l ic).2
    rcases KP.ordinal_trichotomy_l K (ord.mem bΛ) (ord.mem cΛ) with eq|lt|gt
    · exact eq
    · exact (cg.2 b lt good.1).elim
    · exact (good.2 c gt cg.1).elim
  have mini i a (ia : Rd_entry_d i a F) := ((rd i a).mp ia).2
  refine ⟨F,⟨fn0_of_function_l K fn,?_,?_⟩,mini⟩
  · intro t n U i ready a ia
    obtain ⟨f,fs,ifa⟩ := (mini i a ia).1
    exact fs.2.1 t n U i ready a ifa
  · intro t t' n m U V i j ready ready' succ sub a b ia jb
    obtain ⟨f,fs,ifa⟩ := (mini i a ia).1
    have jw := fn.input_mem_of_pairMember jb
    obtain ⟨b₀,b₀Λ,jb₀⟩ := fs.1.2.1 j jw
    have le : b=b₀ ∨ M.mem b b₀ := by
      rcases KP.ordinal_trichotomy_l K (ord.mem (fn.output_mem_of_pairMember jb)) (ord.mem b₀Λ) with eq|lt|gt
      · exact .inl eq
      · exact .inr lt
      · exact ((mini j b jb).2 b₀ gt ⟨f,fs,jb₀⟩).elim
    exact ms_child_label_lower Z charts (fs.2.2 t t' n m U V i j ready ready' succ sub a b₀ ifa jb₀) le

#print axioms ms_child_label_lower
#print axioms actual_ms_coordinate_minimum
end UltimateL.Woodin44.MSCandidate
