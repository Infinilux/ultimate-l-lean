import UltimateL_WoodinGHNestedReady
import UltimateL_WoodinGHOrdinalDiagonal
import UltimateL_WoodinGHHighRankFootprint
import UltimateL_WoodinGHLocalSeedChart
import UltimateL_WoodinGHLocalNamePresentation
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

/- Real sets in a ready Jβ(A,R) cannot all have appeared by a positive
stage b below or equal to the length of a prewellorder whose comparison
is in Jβ(A,R). The quotient itself need only exist in the ambient model. -/
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (lev : Ja_d (M:=M) S β U) (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)

include real idx ar seed lev ready in
theorem gh_ordinal_reals_grow (bb : M.mem b β) (pos : ∃ i, M.mem i b)
    (jc : Ja_d (M:=M) S b C)
    (ord : M.IsOrdinal η) (fn : M.IsSetFunctionFromTo J F R η)
    (onto : M.IsSetSurjectiveOnto J F R η) (wu : M.mem W U)
    (cmp : ∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y))
    (sub : M.MemberSubset b η) :
    ∃ D, M.mem D U ∧ M.MemberSubset D R ∧ ¬ M.mem D C := by
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  have ru := tu S su R rs
  have bu := ((ht b).mp bb).1
  have cu := ja_mem_l S P₀ bb jc.2 lev.2
  obtain ⟨G,gu,read⟩ := gh_ordinal_prefix_inside Z ord fn onto cmp tr lim lev ht cross rs wu bb sub
  obtain ⟨D,du,df,do'⟩ := gh_local_seed_surj Z real idx lim lev su ar seed
  obtain ⟨P,_,H,pu,space,_,_,_,hu,covers,unique,_⟩ :=
    gh_local_named_jensen Z real idx lim tr lev su ready ru cu bu pos jc du df do'
  have tab : GhFiniteTable Z R b C U w :=
    ⟨P,H,pu,space,hu,covers,fun a p r y z apr ay az =>
      unique p r y z ⟨a,apr,ay⟩ ⟨a,apr,az⟩⟩
  exact gh_ordinal_diagonal Z real idx fn onto tr lim lev ru bu cu tab gu read sub

include real idx ar seed lev ready in
theorem gh_ordinal_bound_at (bb : M.mem b β) (pos : ∃ i, M.mem i b)
    (jc : Ja_d (M:=M) S b C)
    (full : ∀ D, M.mem D U → M.MemberSubset D R → M.mem D C) :
    ∀ η F W, M.IsOrdinal η → M.IsSetFunctionFromTo J F R η →
      M.IsSetSurjectiveOnto J F R η → M.mem W U →
      (∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y)) → M.mem η b := by
  intro η F W ord fn onto wu cmp
  have bad (sub : M.MemberSubset b η) : False := by
    obtain ⟨D,du,dr,dc⟩ := gh_ordinal_reals_grow Z real idx ar seed lev su ready bb pos jc
      ord fn onto wu cmp sub
    exact dc (full D du dr)
  rcases KP.ordinal_trichotomy_l K jc.1 ord with rfl|lt|gt
  · exact (bad (fun _ h => h)).elim
  · exact (bad (ord.transitive b lt)).elim
  · exact gt

include real idx ar seed lev ready in
theorem gh_ordinal_bound (xu : M.mem X U)
    (all : ∀ D, M.mem D U → M.MemberSubset D R → M.mem D X) :
    ∃ b, M.mem b β ∧ ∀ η F W, M.IsOrdinal η → M.IsSetFunctionFromTo J F R η →
      M.IsSetSurjectiveOnto J F R η → M.mem W U →
      (∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y)) → M.mem η b := by
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su ready
  obtain ⟨i,ib,Y,jy,xy⟩ := (ja_limit_l S P₀ lim lev.2 X).mp xu
  obtain ⟨b,bb,lt,_,C,jc,tc,_⟩ := gh_nested_larger Z lim tr ib ib
  have xc := ja_mono_l S P₀ (lim.1.mem bb |>.transitive i lt) jy jc X xy
  exact ⟨b,bb,gh_ordinal_bound_at Z real idx ar seed lev su ready bb ⟨i,lt⟩ ⟨lim.1.mem bb,jc⟩
    (fun D du dr => tc X xc D (all D du dr))⟩

include real idx ar seed lev ready in
theorem gh_high_rank_ordinal_bound {α : M.Domain} (lim : M.IsLimitOrdinal α)
    (wa : M.mem w α) (xu : M.mem X U) (rank : Vr_d U α X) :
    ∃ b, M.mem b β ∧ ∀ η F W, M.IsOrdinal η → M.IsSetFunctionFromTo J F R η →
      M.IsSetSurjectiveOnto J F R η → M.mem W U →
      (∀ x y, M.mem x R → M.mem y R → (Rd_entry_d x y W ↔ GhRankLt (M:=M) η F x y)) → M.mem η b := by
  have tu := ja_transitive_l S P₀ seed.transitive lev.2
  have rs : M.mem R S := by
    obtain ⟨p,pr,ts,ps,_⟩ := seed
    exact ts p ps R ((pr R).mpr (.inr rfl))
  exact gh_ordinal_bound Z real idx ar seed lev su ready xu (fun _ du dr =>
    gh_high_rank_contains_real_sets Z real tu lim wa xu rank (tu S su R rs) dr du)

#print axioms gh_ordinal_reals_grow
#print axioms gh_ordinal_bound_at
#print axioms gh_ordinal_bound
#print axioms gh_high_rank_ordinal_bound
end UltimateL.Intro.RankMarker
