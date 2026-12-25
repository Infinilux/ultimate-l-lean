import UltimateL_WoodinGHBoundedLayerCollapse

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

include Z in
set_option maxHeartbeats 2600000 in
/-- Compress *any one fixed bounded test* on arbitrary finite data in
U. The local hull H and its chart are inside U; only its collapse T
is used externally. In particular all ordinal outputs of the test
after the collapse are strictly below ζ. This is neither a global
collapse of U nor preservation of its complete truth predicate. -/
theorem gh_sliding_hard_local_reflection {n}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (φ : Formula 1 n) (cl : φ.FreeClosed) (delta : φ.IsDelta0)
    (l : List M.Domain) (params : ∀ y ∈ l, M.mem y U) :
    ∃ H T L, M.mem H U ∧ M.TransitiveSet T ∧ Mc_iso_d H T L ∧
      (∀ B, M.mem B H → M.MemberSubset B S → Rd_entry_d B B L) ∧
      (∀ i, M.mem i T → M.IsOrdinal i → M.mem i ζ) ∧
      M.mem S H ∧ (∀ y ∈ l, M.mem y H) ∧
      ∀ a b : Fin n → M.Domain, (∀ i, Rd_entry_d (a i) (b i) L) →
        (Formula.satisfies ⟨a,fun _ => S⟩ φ ↔ Formula.satisfies ⟨b,fun _ => S⟩ φ) := by
  have small := (gh_sliding_hard_lengths Z real idx xr hard).1
  obtain ⟨⟨_,_,_,ar,seed,up,⟨su,ready⟩,_,_,_,_,_,_,cf,_⟩,zb,_⟩ := hard
  obtain ⟨_,⟨lz,_⟩,_⟩ := (ZF.cf_omega_countable_l J Z real.1).mp cf
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr up.2
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have ru := tu S su R rs
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z up tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  obtain ⟨h,C,hb,zh,lh,jc,all⟩ :=
    gh_sliding_upper Z tr lim up ht cross zb (S::l) (List.forall_mem_cons.mpr ⟨su,params⟩)
  have tc := ja_transitive_l S P₀ tr jc.2
  have cu := ja_mem_l S P₀ hb jc.2 up.2
  obtain ⟨sc,lc⟩ := List.forall_mem_cons.mp all
  obtain ⟨F,fu,ff,seedhit,r,_,rs'⟩ := gh_local_seed_base Z real idx lim up cu sc (tc S sc) ar seed
  obtain ⟨Init,iu,fn,save,lparam⟩ := gh_local_chart_extend Z real idx lim tr up ru cu fu ff l lc
  let Φ := ⟨2,ghDiffQuery⟩ :: ghPureQueries φ cl
  obtain ⟨D,cat⟩ := gh_slide_catalog Z tu ⟨⟨S,su⟩⟩ Φ
  obtain ⟨H,G,hu,gu,sub,gf,go,closed,anchor⟩ := gh_sliding_level Z real idx seed ar up su ready
    ((ht h).mp hb).1 cu jc sc ⟨ζ,zh⟩ (plain_jensen_limit_rud Z lh jc) iu fn cat
  obtain ⟨p,_,ps⟩ := save r S rs'
  have sh := anchor p S ps
  have inside : M.MemberSubset S H := by
    intro y ys
    obtain ⟨t,_,yt⟩ := seedhit y ys
    obtain ⟨v,_,vy⟩ := save t y yt
    exact anchor v y vy
  let hn : Nonempty {y // M.mem y H} := ⟨⟨S,sh⟩⟩
  let cn : Nonempty {y // M.mem y C} := ⟨⟨S,sc⟩⟩
  have qs := gh_slide_queries Z cat cu tc sub sh sc closed
  have ext := gh_local_fragment_extensional Z sub hn cn tc (fun q hq => by
    obtain rfl := List.mem_singleton.mp hq
    exact qs _ (List.mem_cons_self ..))
  obtain ⟨T,L,tt,iso,reads⟩ := mc_collapse_l P₀ ext
  have keep B (bh : M.mem B H) (bs : M.MemberSubset B S) : Rd_entry_d B B L := by
    obtain ⟨y,_,by'⟩ := (iso.bijection_l K).1.1.2.2 B bh
    exact (mc_fixed_subset_l P₀ tr inside bs ((reads B y).mp by').2).symm ▸ by'
  refine ⟨H,T,L,hu,tt,iso,keep,?_,sh,?_,?_⟩
  · intro i it oi
    by_cases pos : ∃ j, M.mem j i
    · exact small i (gh_sliding_collapse_length Z lim tr up ru hu gu gf go tt iso it oi pos)
    rcases KP.ordinal_trichotomy_l K oi lz.1 with eq|lt|gt
    · exact (pos (eq.symm ▸ lz.2.1)).elim
    · exact lt
    · exact (pos ⟨ζ,gt⟩).elim
  · intro y yl
    obtain ⟨t,_,ty⟩ := lparam y yl
    exact anchor t y ty
  · intro a b link
    have st := (iso.function.bound_l (keep S sh (fun _ => id))).2
    let tn : Nonempty {y // M.mem y T} := ⟨⟨S,st⟩⟩
    have query : GhHullQueries sub hn cn (ghPureQueries φ cl) :=
      fun q hq => qs q (List.mem_cons_of_mem _ hq)
    let ρ : Env (rt_model_l H hn) n :=
      ⟨fun i => ⟨a i,(iso.function.bound_l (link i)).1⟩,fun _ => ⟨S,sh⟩⟩
    let σ : Env (rt_model_l T tn) n :=
      ⟨fun i => ⟨b i,(iso.function.bound_l (link i)).2⟩,fun _ => ⟨S,st⟩⟩
    exact (rt_model_delta_l tc cn delta (image_env_l (ghHullInc sub hn cn) ρ)).symm.trans
      ((gh_local_fragment_agreement sub hn cn φ cl query ρ).symm.trans
        ((iso.toMc_map_d.formula_l hn tn φ cl ρ σ link).trans (rt_model_delta_l tt tn delta σ)))

#print axioms gh_sliding_hard_local_reflection
end UltimateL.Intro.RankMarker
