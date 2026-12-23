import UltimateL_WoodinGHReadyEdges
import UltimateL_WoodinGHPackedPath

/-! The entire program chart exists inside the selected level.
The bound on the path is an internal natural, not a meta-level cutoff. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R P C F η T S B β a b t u L H x y p q c X f g N z D E : M.Domain}


set_predicate GhLocalPath / ghLocalPath_m (w R f g z D E r) in M :=
  ⟪∃ p ∈ R, ∃ y ∈ R, kpair0_sat_l(r,p,y) ∧ GhPackedPath(w,R,f,g,z,D,E,p,y)⟫

theorem ghLocalPath_delta {n} (w R f g z D E r : Term n) :
    (ghLocalPath_m w R f g z D E r).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ghPackedPath_delta ..)))

set_option maxHeartbeats 2000000 in
theorem gh_ready_paths (real : Baire_d J w R) (lim : M.IsLimitOrdinal β)
    (trS : M.TransitiveSet S) (lev : Ja_d (M:=M) S β T)
    (rt : M.mem R T) (dt : M.mem D T) (et : M.mem E T) :
    ∃ U, M.mem U T ∧ GhProgramRows (M:=M) R D E U := by
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) trS lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real rud rt
  obtain ⟨_,xt,prod⟩ := rud.exists_l K .prod rt rt rt
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  have ft := tr R rt f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have gt := tr R rt g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  have zt := tr w wt z zw
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ ghLocalPath_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ ghLocalPath_delta .. }
  let ρ : Env M 7 := ⟨fun i => [w,R,f,g,z,D,E].get i,fun _ => w⟩
  obtain ⟨U,ut,rd⟩ := plain_jensen_limit_separation Z lim trS lev xt φ ρ
    (Fin.cases wt (Fin.cases rt (Fin.cases ft (Fin.cases gt (Fin.cases zt (Fin.cases dt (Fin.cases et (fun i => i.elim0))))))))
  have law r : φ.toUnarySchema.denote ρ r ↔ GhLocalPath w R f g z D E r := by
    simp only [schema_read,φ,ghLocalPath_sat_l Z.1]
    rfl
  have read p y (pr : M.mem p R) (yr : M.mem y R) :
      Rd_entry_d p y U ↔ GhPackedPath w R f g z D E p y := by
    constructor
    · rintro ⟨r,py,rU⟩
      obtain ⟨_,_,_,_,tag,h⟩ := (law r).mp ((rd r).mp rU).2
      obtain ⟨rfl,rfl⟩ := J.injective py tag
      exact h
    · intro h
      obtain ⟨r,py⟩ := J.total p y
      exact ⟨r,py,(rd r).mpr ⟨(prod r).mpr ⟨p,y,pr,yr,py⟩,(law r).mpr ⟨p,pr,y,yr,py,h⟩⟩⟩
  refine ⟨U,ut,fun p y pr yr => ?_⟩
  rw [read p y pr yr,gh_packed_path Z real idx zero zw pr]
  exact or_congr Iff.rfl (exists_congr fun q => and_congr_right fun qr =>
    and_congr_right fun _ => (read q y qr yr).symm)

theorem gh_ready_programs (real : Baire_d J w R) (lim : M.IsLimitOrdinal β)
    (trS : M.TransitiveSet S) (lev : Ja_d (M:=M) S β T)
    (rt : M.mem R T) (pt : M.mem P T) (ct : M.mem C T) (tags : GhTags (M:=M) R a b t u)
    (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y)) :
    ∃ U, M.mem U T ∧ GhPrograms Z w R η F P a b t u U := by
  obtain ⟨D,dt,d⟩ := gh_ready_emit Z real lim trS lev rt tags.ar
  obtain ⟨E,et,e⟩ := gh_ready_go Z real lim trS lev rt pt ct tags ord fn cmp
  obtain ⟨U,ut,h⟩ := gh_ready_paths Z real lim trS lev rt dt et
  refine ⟨U,ut,fun p y pr yr => (h p y pr yr).trans ?_⟩
  exact or_congr (d p y pr yr) (exists_congr fun q => and_congr_right fun qr =>
    and_congr (e p q pr qr) Iff.rfl)

theorem gh_ready_program_cover (real : Baire_d J w R) (ad : AD_d J)
    (seed : Seed (M:=M) B R S) (tr : M.TransitiveSet T) (st : M.mem S T)
    (ready : GhReadyAt (M:=M) S T st)
    (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (onto : M.IsSetSurjectiveOnto J F R η) (ct : M.mem C T)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y C ↔ GhRankLt (M:=M) η F x y)) :
    ∃ U, M.mem U T ∧ ∀ A, (∀ i, M.mem i η → ∃ x, M.mem x R ∧ M.mem x A ∧ Rd_entry_d x i F) →
      GhCoverGoal (M:=M) R η F U A := by
  obtain ⟨_,lim,lev,_,_⟩ := gh_ready_limit Z tr st ready
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  obtain ⟨P,pt,resp⟩ := gh_ready_responses Z real tr rs st seed.transitive ready
  obtain ⟨a,b,t,u,tags⟩ := gh_tags Z real
  obtain ⟨U,ut,prog⟩ := gh_ready_programs Z real lim seed.transitive lev
    (tr S st R rs) pt ct tags ord fn cmp
  have ops := gh_program_ops Z real tags resp prog ord fn.1.2 onto
  exact ⟨U,ut,fun _ hit => gh_cover_of_ops Z real ord ops hit ad⟩

#print axioms gh_ready_paths
#print axioms gh_ready_programs
#print axioms gh_ready_program_cover
end UltimateL.Intro.RankMarker
