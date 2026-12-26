import UltimateL_WoodinGHSlidingUnbounded
import UltimateL_WoodinGHBoundedCoding
import YesMetaZFC.SetTheory.InnerModel.Order.Relation
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}


variable (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β U)

include Z lim tr lev in
/-- The rectangular bounded separation used by the coding interpreter.
No assertion of KP in the ready level is needed. -/
theorem gh_sliding_relation {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (au : M.mem A U) (bu : M.mem B U) (params : ∀ i, M.mem (ρ.bound i) U) :
    ∃ D, M.mem D U ∧ ∀ x y, Rd_entry_d x y D ↔
      M.mem x A ∧ M.mem y B ∧ φ.toBinarySchema.denote ρ x y := by
  obtain ⟨d,db,C,jc,all⟩ := gh_support_finite Z lim lev [A,B]
    (List.forall_mem_cons.mpr ⟨au,List.forall_mem_cons.mpr ⟨bu,by simp⟩⟩)
  have tc := ja_transitive_l S P₀ tr jc.2
  have cu := ja_mem_l S P₀ db jc.2 lev.2
  have ac := all A (by simp)
  have bc := all B (by simp)
  obtain ⟨Q,qu,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim lev) au bu
  obtain ⟨D,du,read⟩ := plain_jensen_limit_separation Z lim tr lev qu (rw_slice_s φ) (ρ.push C)
    (Fin.cases cu params)
  refine ⟨D,du,?_⟩
  intro x y
  constructor
  · rintro ⟨p,pxy,pd⟩
    obtain ⟨pq,ok⟩ := (read p).mp pd
    obtain ⟨u,ua,v,vb,puv⟩ := (prod p).mp pq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pxy puv
    obtain ⟨r,_,s,_,prs,test⟩ := (rw_slice_sat_l Z.1 φ ρ C p).mp ok
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pxy prs
    exact ⟨ua,vb,test⟩
  rintro ⟨xa,yb,h⟩
  obtain ⟨p,pxy⟩ := J.total x y
  exact ⟨p,pxy,(read p).mpr ⟨(prod p).mpr ⟨x,xa,y,yb,pxy⟩,
    (rw_slice_sat_l Z.1 φ ρ C p).mpr ⟨x,tc A ac x xa,y,tc B bc y yb,pxy,h⟩⟩⟩

include lim tr lev in
theorem gh_sliding_trim
    (ru : M.mem R U) (eu : M.mem η U) (gu : M.mem G U)
    (ff : M.IsSetFunctionFromTo J F R η) (read : GhPrefixReads (M:=M) R F G η) :
    M.mem F U := by
  obtain ⟨Q,qu,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim lev) ru eu
  let φ : Delta0UnarySchema 1 := {
    code := closedₛ .mem .newest (.bound 1)
    delta0 := deltaₛ .mem _ _ }
  let ρ : Env M 1 := ⟨fun _ => G,fun _ => G⟩
  obtain ⟨D,du,cut⟩ := plain_jensen_limit_separation Z lim tr lev qu φ ρ (fun _ => gu)
  have rule p : M.mem p D ↔ M.mem p Q ∧ M.mem p G := cut p
  have eq : D = F := by
    refine Z.1.eq_of_same_members D F fun p => ?_
    constructor
    · intro pd
      obtain ⟨pq,pg⟩ := (rule p).mp pd
      obtain ⟨y,yr,i,ie,pyi⟩ := (prod p).mp pq
      obtain ⟨q,qyi,qf⟩ := (read i ie y yr).mp ⟨p,pyi,pg⟩
      exact J.unique qyi pyi ▸ qf
    intro pf
    obtain ⟨y,i,pyi⟩ := ff.1.1 p pf
    have yr := ff.input_mem_of_pairMember ⟨p,pyi,pf⟩
    have ie := ff.output_mem_of_pairMember ⟨p,pyi,pf⟩
    obtain ⟨q,qyi,qg⟩ := (read i ie y yr).mpr ⟨p,pyi,pf⟩
    exact (rule p).mpr ⟨(prod p).mpr ⟨y,yr,i,ie,pyi⟩,J.unique qyi pyi ▸ qg⟩
  exact eq ▸ du

include Z in
theorem gh_sliding_old_map
    (seed : Seed (M:=M) A R S) (up : Ja_d S β U) (su : M.mem S U)
    (ready : GhReadyAt (M:=M) S U su) (eb : M.mem η β)
    (fn : M.IsSetFunctionFromTo J F R η) (onto : M.IsSetSurjectiveOnto J F R η)
    (cu : M.mem C U) (cmp : ∀ x y, M.mem x R → M.mem y R →
      (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y)) : M.mem F U := by
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr up.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z up tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  obtain ⟨G,gu,read⟩ := gh_ordinal_prefix_inside Z (up.1.mem eb) fn onto cmp tr lim up ht cross rs cu
    eb (fun _ i => i)
  exact gh_sliding_trim Z lim tr up (tu S su R rs) ((ht η).mp eb).1 gu fn read

#print axioms gh_sliding_relation
#print axioms gh_sliding_old_map
end UltimateL.Intro.RankMarker
