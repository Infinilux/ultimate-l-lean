import UltimateL_WoodinGHSlidingMatrix
import UltimateL_WoodinGHSeedFromLocalNorm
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


variable (lim : M.IsLimitOrdinal β) (tr : M.TransitiveSet S) (lev : Ja_d S β X)
    (real : Baire_d J w R) (rx : M.mem R X)


set_predicate GhSlidingPull / ghSlidingPull_m (θ F D x y) in M :=
  ⟪∃ i ∈ θ, ∃ j ∈ θ, rd_entry0_sat_l(x,i,F) ∧ rd_entry0_sat_l(y,j,F) ∧ rd_entry0_sat_l(i,j,D)⟫

theorem gh_sliding_pull_delta {n} (θ F D x y : Term n) :
    (ghSlidingPull_m θ F D x y).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (rd_entry0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

include lim tr lev real rx in
set_option maxHeartbeats 2150000 in
/-- The outer surjection H need not belong to X. Only the induced
comparison on the old ordinal is brought down by double coding. -/
theorem gh_sliding_move
    (ad : AD_d J) (ord : M.IsOrdinal θ) (ox : M.mem θ X) (fx : M.mem F X)
    (fn : M.IsSetFunctionFromTo J F R θ) (surj : M.IsSetSurjectiveOnto J F R θ)
    (oe : M.IsOrdinal η) (hn : M.IsSetFunctionFromTo J H θ η)
    (ho : M.IsSetSurjectiveOnto J H θ η) :
    GhSlideLength Z R X η := by
  obtainₛ E,_er,readE := ⟪i,j ∈ θ | GhRankLt(η,H,i,j)⟫ using J
  obtain ⟨D,dx,readD⟩ := gh_sliding_matrix Z lim tr lev real rx ad ord ox fx fn.1.2 surj E
  have read i j (it : M.mem i θ) (jt : M.mem j θ) :
      Rd_entry_d i j D ↔ GhRankLt (M:=M) η H i j := by
    have Eij : Rd_entry_d i j E ↔ M.mem i θ ∧ M.mem j θ ∧ GhRankLt (M:=M) η H i j := readE i j
    rw [readD,Eij,and_iff_right it,and_iff_right jt,and_iff_right it,and_iff_right jt]
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ghSlidingPull_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ gh_sliding_pull_delta .. }
  let ρ : Env M 3 := ⟨fun i => [θ,F,D].get i,fun _ => θ⟩
  obtain ⟨C,cx,cut⟩ := gh_sliding_relation Z lim tr lev φ ρ rx rx
    (Fin.cases ox (Fin.cases fx (Fin.cases dx (fun i => i.elim0))))
  have law x y (xr : M.mem x R) (yr : M.mem y R) :
      Rd_entry_d x y C ↔ GhSlidingPull θ F D x y := by
    rw [cut,and_iff_right xr,and_iff_right yr]
    simp only [φ,schema_eval,ghSlidingPull_sat_l Z.1]
    rfl
  obtainₛ (point) G,gf,value := ⟪x ∈ R ↦ a ∈ η |
    ∃ i ∈ θ, rd_entry0_sat_l(x,i,F) ∧ rd_entry0_sat_l(i,a,H)⟫ using J
  case value =>
    intro x xr
    obtain ⟨i,it,xi⟩ := fn.2.2 x xr
    obtain ⟨a,ae,ia⟩ := hn.2.2 i it
    refine ⟨a,ae,⟨i,it,xi,ia⟩,?_⟩
    rintro b ⟨j,_,xj,jb⟩
    obtain rfl := fn.1.2 x _ _ xi xj
    exact hn.1.2 i _ _ ia jb
  refine ⟨oe,G,C,gf,?_,cx,?_⟩
  · intro a ae
    obtain ⟨i,it,ia⟩ := ho a ae
    obtain ⟨x,xr,xi⟩ := surj i it
    exact ⟨x,xr,(value x a).mpr ⟨xr,i,it,xi,ia⟩⟩
  intro x y xr yr
  refine (law x y xr yr).trans ⟨?_,?_⟩
  · rintro ⟨i,it,j,jt,xi,yj,ij⟩
    obtain ⟨a,ae,ia,b,be,jb,ab⟩ := (read i j it jt).mp ij
    exact ⟨a,ae,(value x a).mpr ⟨xr,i,it,xi,ia⟩,b,be,(value y b).mpr ⟨yr,j,jt,yj,jb⟩,ab⟩
  rintro ⟨a,ae,xa,b,be,yb,ab⟩
  obtain ⟨_,i,it,xi,ia⟩ := (value _ _).mp xa
  obtain ⟨_,j,jt,yj,jb⟩ := (value _ _).mp yb
  exact ⟨i,it,j,jt,xi,yj,(read i j it jt).mpr ⟨a,ae,ia,b,be,jb,ab⟩⟩

include real in
theorem gh_sliding_hard_move
    (ad : AD_d J) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (kz : M.mem κ ζ) (oe : M.IsOrdinal η) (ne : ∃ z, M.mem z η)
    (hn : M.IsSetFunctionFromTo J H κ η) (ho : M.IsSetSurjectiveOnto J H κ η) :
    GhSlideLength Z R U η := by
  obtain ⟨small,un⟩ := gh_sliding_hard_lengths Z real idx xr hard
  obtain ⟨θ,kt,ord,F,C,fn,surj,cu,cmp⟩ := un κ kz
  have tz := small θ ⟨ord,F,C,fn,surj,cu,cmp⟩
  obtain ⟨⟨_,_,_,_,seed,up,⟨su,ready⟩,_⟩,zb,_⟩ := hard
  have tb := up.1.transitive ζ zb θ tz
  have fu := gh_sliding_old_map Z seed up su ready tb fn surj cu cmp
  have ts := seed.transitive
  have tu := ja_transitive_l S P₀ ts up.2
  obtain ⟨lu,ht⟩ := gh_native_jensen_ready_height Z up tu su ready
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact ts p ps R ((pr R).mpr (.inr rfl))
  obtain ⟨G,gn,go⟩ := gh_totalize_subset_surjection Z (ord.transitive κ kt) ne hn ho
  exact gh_sliding_move Z lu ts up real (tu S su R rs) ad ord ((ht θ).mp tb).1 fu fn surj oe gn go

include real in
/-- ζ is an initial ordinal in N, not just inside its old carrier.
No cofinality sequence was moved from N to U. -/
theorem gh_sliding_hard_cardinal
    (ad : AD_d J) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) :
    M.IsCardinal J ζ := by
  have small := (gh_sliding_hard_lengths Z real idx xr hard).1
  have cf := hard.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,⟨lz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  refine ⟨lz.1,?_⟩
  rintro κ kz ⟨H,bij⟩
  exact KP.mem_irrefl_d K ζ (small ζ
    (gh_sliding_hard_move Z real ad idx xr hard kz lz.1 lz.2.1 bij.1.1 bij.2))

#print axioms gh_sliding_move
#print axioms gh_sliding_hard_move
#print axioms gh_sliding_hard_cardinal
end UltimateL.Intro.RankMarker
