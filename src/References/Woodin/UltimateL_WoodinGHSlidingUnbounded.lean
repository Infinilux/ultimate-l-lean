import UltimateL_WoodinGHSlidingDiagonal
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
set_option maxHeartbeats 1560000 in
/-- One and the same sublevel names all B ∈ P. Its finite-word
chart and the rank table suffice to rule out even *partial* unbounded
graphs on the real space. -/
theorem gh_sliding_no_unbounded
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (lev : Ja_d S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (pu : M.mem P U) (power : GhSlidingPower (M:=M) R U P)
    (height : GhSlideHeight (M:=M) w R U ζ) (zb : M.mem ζ β)
    (fu : M.mem F U) (ub : GhSlideUnbounded (M:=M) R ζ F) : False := by
  have tr := seed.transitive
  have trans := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev trans su ready
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  have ru := trans S su R rs
  obtain ⟨V,ν,W,rw,zn,cut⟩ := height
  obtain ⟨H,hu,rank⟩ := gh_sliding_ranks Z real seed lev su ready pu power rw zn cut zb
  obtain ⟨i,ib,Y,jy,py⟩ := (ja_limit_l S P₀ lim lev.2 P).mp pu
  obtain ⟨b,bb,lt,_,D,jd,td,_⟩ := gh_nested_larger Z lim tr ib ib
  have pd := ja_mono_l S P₀ ((lim.1.mem bb).transitive i lt) jy jd P py
  have du := ja_mem_l S P₀ bb jd lev.2
  obtain ⟨FS,fsu,fs,onto⟩ := gh_local_seed_surj Z real idx lim lev su ar seed
  obtain ⟨T,L,C,tu,_,lu,order,_,cu,covers,unique,_⟩ :=
    gh_local_named_jensen Z real idx lim tr lev su ready ru du ((ht b).mp bb).1
      ⟨i,lt⟩ ⟨lim.1.mem bb,jd⟩ fsu fs onto
  obtain ⟨G,gu,list⟩ := gh_sliding_listing Z real idx lim tr lev ru pu power rw zn cut
    ((ht ζ).mp zb).1 hu rank tu lu order cu (fun B bp => covers B (td P pd B bp)) unique fu ub
  exact gh_sliding_diagonal Z real idx seed lev su ready pu power gu list

include Z in
set_option maxHeartbeats 1560000 in
/-- The cofinality obstruction is internal to U. The ambient cofinality
is ω despite the lack of an unbounded partial graph *in U*. -/
theorem gh_sliding_hard_unbounded
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) :
    ∀ F, M.mem F U → ¬ GhSlideUnbounded (M:=M) R ζ F := by
  obtain ⟨⟨_,_,_,ar,seed,lev,⟨su,ready⟩,root,_,_,_,_,_,_,V,ν,W,rw,ez,cut⟩,zb,_,high⟩ := hard
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have rud := plain_jensen_limit_rud Z lim lev
  have wu := ((ht w).mp (gh_native_ready_above_omega Z real seed lev tu su ready)).1
  obtain ⟨q,hit⟩ := (gh_fixed_hit_exists Z tu rud real.1 wu).mp root
  obtain ⟨α,X,D,frame⟩ := (gh_cut_frames Z tu rud real.1 wu).mp hit
  obtain ⟨P,pu,power⟩ := gh_sliding_power Z real seed lev su ready xr frame
    (fun h => high q hit ((gh_hf_height Z frame).mpr h))
  exact fun _ fu => gh_sliding_no_unbounded Z real idx ar seed lev su ready pu power
    ⟨V,ν,W,rw,(rw.2.2.1.bound_l ez).2,cut⟩ zb fu

/-- An actual length measured by a strict comparison graph in the old carrier. -/
def GhSlideLength (R U η : M.Domain) : Prop :=
  M.IsOrdinal η ∧ ∃ F W, M.IsSetFunctionFromTo J F R η ∧ M.IsSetSurjectiveOnto J F R η ∧
    M.mem W U ∧ ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y)

include Z in
set_option maxHeartbeats 1480000 in
/-- In a hard instance the ordinal height of the actual U-coded
prewellorderings *equals* the first missing Wadge rank. In particular
ζ is strictly above every such length, not just ≥ its Wadge cut δ. -/
theorem gh_sliding_hard_lengths
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) :
    (∀ η, GhSlideLength Z R U η → M.mem η ζ) ∧
    (∀ i, M.mem i ζ → ∃ η, M.mem i η ∧ GhSlideLength Z R U η) := by
  have no := gh_sliding_hard_unbounded Z real idx xr hard
  obtain ⟨⟨_,_,_,_,seed,lev,⟨su,ready⟩,_,_,_,_,_,_,cf,V,ν,W,rw,ez,cut⟩,zb,_⟩ := hard
  obtain ⟨_,⟨lz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  constructor
  · rintro η ⟨ord,F,C,fn,onto,cu,cmp⟩
    have bad (s : M.MemberSubset ζ η) : False := by
      obtain ⟨G,gu,read⟩ := gh_ordinal_prefix_inside Z ord fn onto cmp tr lim lev ht cross rs cu zb s
      apply no G gu
      refine ⟨fun x i j xR iz jz xi xj =>
        fn.1.2 x i j ((read i iz x xR).mp xi) ((read j jz x xR).mp xj),?_⟩
      intro ρ rz
      obtain ⟨i,iz,ri⟩ := lz.2.2 ρ rz
      obtain ⟨y,yr,yi⟩ := onto i (s i iz)
      exact ⟨i,iz,ri,y,yr,(read i iz y yr).mpr yi⟩
    rcases KP.ordinal_trichotomy_l K ord lz.1 with rfl|lt|gt
    · exact (bad (fun _ h => h)).elim
    · exact lt
    exact (bad (ord.transitive ζ gt)).elim
  intro i iz
  obtain ⟨Y,_,iy⟩ := rw.2.2.2.1 i (rw.2.1.transitive ζ (rw.2.2.1.bound_l ez).2 i iz)
  obtain ⟨_,C,_,cu,tab⟩ := gh_ready_real_table Z real seed tu su ready ((cut Y i iy).mpr iz)
  obtain ⟨η,F,ord,ie,ff,fo,cmp⟩ := gh_ready_real_rank Z rw iy tab
  exact ⟨η,ie,ord,F,C,ff,fo,cu,cmp⟩

#print axioms gh_sliding_no_unbounded
#print axioms gh_sliding_hard_unbounded
#print axioms gh_sliding_hard_lengths
end UltimateL.Intro.RankMarker
