import UltimateL_WoodinGHNormSuccessorUnion

/-! Adjoining arbitrary finite parameters to a named seed, and converting
any nonempty internally named set to an actual total surjection from R,
all within the same genuine successor (not Replacement there). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1100000

private set_predicate HasName / hasName_m (S C r) in M :=
  ⟪∃ y ∈ S, rd_entry0_sat_l(r,y,C)⟫

variable {w R f g V U S F : M.Domain}

include Z in
theorem gh_norm_finite_named_seed (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (tv : M.TransitiveSet V) (step : Jh_step_d V U) (ru : M.mem R U)
    (su : M.mem S U) (fu : M.mem F U) (names : GhNormPartialNames (M:=M) R S F)
    (extra : List M.Domain) (store : ∀ a∈extra,M.mem a U) :
    ∃ X G, M.mem X U ∧ M.mem G U ∧ GhNormPartialNames (M:=M) R X G ∧
      ∀ y, M.mem y X ↔ M.mem y S ∨ y∈extra := by
  induction extra with
  | nil => exact ⟨S,F,su,fu,names,fun y=>by simp⟩
  | cons a as ih =>
    obtain ⟨X,G,xu,gu,xn,read⟩ := ih (fun b h=>store b (List.mem_cons_of_mem _ h))
    obtain ⟨Y,L,yu,sing,lu,yn⟩ := gh_norm_successor_single_cover Z tv step
      (store a List.mem_cons_self) ru ((real.2 f).mpr (fn0_function_l K idx.fst))
    obtain ⟨B,H,bu,un,hu,bn⟩ := gh_norm_successor_union_cover Z real idx tv step ru xu yu gu xn lu yn
    refine ⟨B,H,bu,hu,bn,fun y=>?_⟩
    rw [un y,read y,sing y,List.mem_cons]
    exact ⟨fun h=>h.elim (fun n=>n.elim Or.inl (fun p=>.inr (.inr p))) (fun p=>.inr (.inl p)),
      fun h=>h.elim (fun n=>.inl (.inl n)) (fun n=>n.elim Or.inr (fun p=>.inl (.inr p)))⟩

include Z in
theorem gh_norm_surjection_from_partial_names {d : M.Domain} (tv : M.TransitiveSet V) (step : Jh_step_d V U)
    (ru : M.mem R U) (su : M.mem S U) (fu : M.mem F U) (names : GhNormPartialNames (M:=M) R S F)
    (ds : M.mem d S) : ∃ G, M.mem G U ∧ M.IsSetFunctionFromTo J G R S ∧ M.IsSetSurjectiveOnto J G R S := by
  have rud := (jh_step_spec_l K₁ step).1
  have tr := jh_step_transitive_l K₁ tv step
  have du := tr S su d ds
  obtain ⟨P,pu,pr⟩ := gh_club_product Z rud ru su
  obtain ⟨Y,yu,yd⟩ := rud.exists_l K .diff fu pu fu
  obtain ⟨C,cu,cd⟩ := rud.exists_l K .diff fu yu fu
  have cut p : M.mem p C ↔ M.mem p F ∧ M.mem p P := by
    rw [cd p];change (_ ∧ ¬M.mem p Y) ↔ _
    rw [yd p];change (_ ∧ ¬(_ ∧ ¬ _)) ↔ _
    exact ⟨fun h=>⟨h.1,Classical.byContradiction fun n=>h.2 ⟨h.1,n⟩⟩,fun h=>⟨h.1,fun n=>n.2 h.2⟩⟩
  have clean r y : Rd_entry_d r y C ↔ M.mem r R ∧ M.mem y S ∧ Rd_entry_d r y F := by
    constructor
    · rintro ⟨p,pc,cp⟩
      obtain ⟨pf,pp⟩ := (cut p).mp cp
      obtain ⟨r',rr,y',ys,pc'⟩ := (pr p).mp pp
      obtain ⟨rfl,rfl⟩ := J.injective pc pc'
      exact ⟨rr,ys,p,pc,pf⟩
    · rintro ⟨rr,ys,p,pc,pf⟩
      exact ⟨p,pc,(cut p).mpr ⟨pf,(pr p).mpr ⟨r,rr,y,ys,pc⟩⟩⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ hasName_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ρ : Env M 2 := ⟨fun i=>[S,C].get i,fun _=>R⟩
  obtain ⟨D,eu,dom⟩ := gh_norm_successor_separation Z tv step ru φ ρ (Fin.cases su (Fin.cases cu (fun i=>i.elim0)))
  have dr r : M.mem r D ↔ ∃y,Rd_entry_d r y C := by
    have cutD : M.mem r D ↔ M.mem r R ∧ HasName (M:=M) S C r := by
      rw [dom r];simp only [φ,schema_eval,hasName_sat_l Z.1];rfl
    exact cutD.trans ⟨fun ⟨_,y,_,ry⟩=>⟨y,ry⟩,fun ⟨y,ry⟩=>⟨((clean r y).mp ry).1,y,((clean r y).mp ry).2.1,ry⟩⟩
  obtain ⟨E,mu,rem⟩ := rud.exists_l K .diff ru eu ru
  obtain ⟨s,su',ss⟩ := rud.exists_l K .pair du du du
  have sng y : M.mem y s ↔ y=d := (ss y).trans or_self_iff
  obtain ⟨Q,qu,qr⟩ := gh_club_product Z rud mu su'
  obtain ⟨G,gu,gr⟩ := rud.union_l K cu qu
  have row r y : Rd_entry_d r y G ↔ Rd_entry_d r y C ∨ (M.mem r R ∧ ¬M.mem r D ∧ y=d) := by
    constructor
    · rintro ⟨p,pc,pg⟩
      rcases (gr p).mp pg with h|h
      · exact .inl ⟨p,pc,h⟩
      · obtain ⟨r',re,y',ys,pc'⟩ := (qr p).mp h
        obtain ⟨rfl,rfl⟩ := J.injective pc pc'
        exact .inr ⟨((rem r).mp re).1,((rem r).mp re).2,(sng y).mp ys⟩
    · rintro (⟨p,pc,pC⟩|⟨rr,nd,eq⟩)
      · exact ⟨p,pc,(gr p).mpr (.inl pC)⟩
      · obtain ⟨p,pc⟩ := J.total r y
        exact ⟨p,pc,(gr p).mpr (.inr ((qr p).mpr ⟨r,(rem r).mpr ⟨rr,nd⟩,y,(sng y).mpr eq,pc⟩))⟩
  have total r (rr : M.mem r R) : ∃ y, M.mem y S ∧ Rd_entry_d r y G := by
    by_cases h : M.mem r D
    · obtain ⟨y,ry⟩ := (dr _).mp h
      exact ⟨y,((clean r y).mp ry).2.1,(row r y).mpr (.inl ry)⟩
    · exact ⟨d,ds,(row r d).mpr (.inr ⟨rr,h,rfl⟩)⟩
  refine ⟨G,gu,⟨⟨?_,?_⟩,?_,total⟩,?_⟩
  · intro p pg
    rcases (gr p).mp pg with h|h
    · obtain ⟨r,_,y,_,pc⟩ := (pr p).mp ((cut p).mp h).2
      exact ⟨r,y,pc⟩
    · obtain ⟨r,_,y,_,pc⟩ := (qr p).mp h
      exact ⟨r,y,pc⟩
  · intro r x y rx ry
    rcases (row r x).mp rx with h|⟨_,nd,xd⟩ <;> rcases (row r y).mp ry with j|⟨_,nd',yd'⟩
    · obtain ⟨rr,xs,rx'⟩ := (clean r x).mp h
      obtain ⟨_,ys,ry'⟩ := (clean r y).mp j
      exact names.unique Z rr xs ys rx' ry'
    · exact (nd' ((dr r).mpr ⟨x,h⟩)).elim
    · exact (nd ((dr r).mpr ⟨y,j⟩)).elim
    · exact xd.trans yd'.symm
  · intro r
    exact ⟨fun rr=>(total r rr).imp fun _ h=>h.2,fun ⟨y,ry⟩=>((row r y).mp ry).elim
      (fun h=>((clean r y).mp h).1) (fun h=>h.1)⟩
  · intro y ys
    obtain ⟨r,rr,ry⟩ := names.1 y ys
    exact ⟨r,rr,(row r y).mpr (.inl ((clean r y).mpr ⟨rr,ys,ry⟩))⟩

#print axioms gh_norm_finite_named_seed
#print axioms gh_norm_surjection_from_partial_names
end UltimateL.Intro.RankMarker
