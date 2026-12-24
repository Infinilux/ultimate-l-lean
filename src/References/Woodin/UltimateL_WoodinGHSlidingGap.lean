import UltimateL_WoodinGHSlidingHard
import UltimateL_WoodinGHUnionWadgeCut
import UltimateL_WoodinGHCountableUnion
import UltimateL_WoodinGHParameterUniverse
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

include Z in
set_option maxHeartbeats 820000 in
private theorem gh_sliding_piece
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U)
    (yu : M.mem Y U) (zu : M.mem z U) (nu : M.mem n U) :
    ∃ B, M.mem B U ∧ ∀ c, M.mem c B ↔ M.mem c Y ∧ Rd_entry_d z n c := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨fun i => [z,n].get i,fun _ => z⟩
  obtain ⟨B,bu,cut⟩ := plain_jensen_limit_separation Z lim trS up yu φ ρ
    (Fin.cases zu (Fin.cases nu (fun i => i.elim0)))
  exact ⟨B,bu,fun c => by rw [cut]; simp only [schema_read,φ,rd_entry0_sat_l Z.1]; rfl⟩

include Z in
set_option maxHeartbeats 1250000 in
/-- If the same carrier contained only SCS real sets, every
actual digit-slice of the recoded graph would be SCS and
the fixed test would be solved by the internal countable union. -/
theorem gh_sliding_old_success
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (xr : M.mem x R) (th : Theta J R θ)
    (cut : GhSlidingMinimum Z w R I x f g E A S U β ζ)
    (allOld : ∀ B, M.mem B U → M.MemberSubset B R → GhTwoSuslin Z w R B) :
    ∃ G, GhFixedGoal (M:=M) x f g G R ∧ GhTwoSuslin Z w R G := by
  obtain ⟨_,_,_,ar,seed,up,⟨su,ready⟩,root,_,cf,_⟩ := cut
  have tu := ja_transitive_l S P₀ seed.transitive up.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z up tu su ready
  have wb := gh_native_ready_above_omega Z real seed up tu su ready
  have wu := ((ht w).mp wb).1
  obtain ⟨H,Q,T,L,all,names,tt,iso,fix,st,good,dec⟩ :=
    gh_sliding_fixed_collapse Z real idx dc xr seed ar up su ready root cf
  obtain ⟨D,z,dr,hit,zw,patch⟩ :=
    gh_sliding_recode Z real idx dc xr seed ar up su ready all names tt iso fix st good dec
  obtainₛ V,un := ⟪w ∪ R⟫
  obtainₛ W,_rel,read := ⟪i,c ∈ V | c ∈ D ∧ rd_entry0_sat_l(z,i,c)⟫ using J
  refine ⟨D,hit,gh_two_suslin_of_presented Z real ad dc th ?_⟩
  apply gh_countable_union Z real ad dc th W _ D
  · intro c
    constructor
    · intro cd
      have cr := dr c cd
      obtain ⟨n,nw,zn⟩ := ((real.2 c).mp cr).2.2 z zw
      exact ⟨cr,n,nw,(read n c).mpr ⟨(un n).mpr (.inl nw),(un c).mpr (.inr cr),cd,zn⟩⟩
    · rintro ⟨_,n,_,nc⟩
      exact ((read n c).mp nc).2.2.1
  · intro n nw G row
    obtain ⟨Y,yu,yr,agree⟩ := patch n nw
    obtain ⟨B,bu,law⟩ := gh_sliding_piece Z lim seed.transitive up yu (tu w wu z zw) (tu w wu n nw)
    have eq : G = B := by
      apply Z.1.eq_of_same_members
      intro c
      rw [row,law]
      constructor
      · rintro ⟨cr,nc⟩
        obtain ⟨_,_,cd,zn⟩ := (read n c).mp nc
        exact ⟨(agree c cr zn).mp cd,zn⟩
      · rintro ⟨cy,zn⟩
        have cr := yr c cy
        exact ⟨cr,(read n c).mpr ⟨(un n).mpr (.inl nw),(un c).mpr (.inr cr),(agree c cr zn).mpr cy,zn⟩⟩
    subst G
    exact (gh_martin_two_suslin Z real ad dc th (allOld B bu fun c h => yr c ((law c).mp h).1)).1

include Z in
set_option maxHeartbeats 1260000 in
/-- The SCS height is strictly below the actual first omitted degree,
not merely weakly below it. All real sets in the old carrier come from
degrees below ζ, and a genuine non-SCS real set is among them. -/
theorem gh_sliding_gap_cut (gap : GhIndexedGap Z w R θ I x f g) :
    ∃ E A S U β ζ V δ, GhSlidingHard Z w R I x f g E A S U β ζ ∧
      GhSCSUniverse Z w R f g V ∧ GhUnionHeight (M:=M) V δ ∧ M.IsCardinal J δ ∧
      M.mem δ ζ ∧ ∃ B, M.mem B U ∧ M.MemberSubset B R ∧ ¬ GhTwoSuslin Z w R B := by
  have miss : ¬ ∃ G, GhFixedGoal (M:=M) x f g G R ∧ GhTwoSuslin Z w R G := by
    rintro ⟨G,yes,scs⟩
    exact gap.miss ⟨decode,decode_closed,G,yes,
      (gh_martin_two_suslin Z gap.real gap.ad gap.dc gap.theta scs).1⟩
  obtain ⟨E,A,S,U,β,ζ,cut⟩ := gh_sliding_start Z gap.real gap.ad gap.dc gap.idx gap.finite
    gap.xr gap.minimum gap.start
  have hard := gh_sliding_hard Z gap.real gap.ad gap.dc gap.idx gap.finite gap.xr gap.theta cut miss
  have bad : ∃ B, M.mem B U ∧ M.MemberSubset B R ∧ ¬ GhTwoSuslin Z w R B := by
    apply Classical.byContradiction
    exact fun no => miss (gh_sliding_old_success Z gap.real gap.ad gap.dc gap.idx gap.xr gap.theta cut
      fun B bu br => Classical.byContradiction fun h => no ⟨B,bu,br,h⟩)
  obtain ⟨V,un⟩ := gh_parameter_universe Z gap.real gap.idx
  obtain ⟨δ,height,card,_,_⟩ := gh_union_height Z gap.real gap.idx gap.ad gap.dc gap.theta un
  refine ⟨E,A,S,U,β,ζ,V,δ,hard,un,height,card,?_,bad⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,P,ν,W,rw,ez,law⟩ := cut
  obtain ⟨B,bu,br,no⟩ := bad
  obtain ⟨ρ,ra,rb⟩ := rw.2.2.1.2.1 B ((rw.1 B).mpr br)
  have rz := (law B ρ rb).mp bu
  have oz := rw.2.1.mem (rw.2.2.1.bound_l ez).2
  rcases KP.ordinal_trichotomy_l K card.1 (rw.2.1.mem ra) with eq|lt|gt
  · exact eq.symm ▸ rz
  · exact oz.transitive ρ rz δ lt
  exact (no ((gh_union_wadge_trees Z gap.real gap.idx gap.ad gap.dc gap.theta un height rw rb).mpr gt)).elim

#print axioms gh_sliding_old_success
#print axioms gh_sliding_gap_cut
end UltimateL.Intro.RankMarker
