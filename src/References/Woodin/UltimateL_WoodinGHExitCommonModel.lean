import UltimateL_WoodinGHSignedExitDecoder
import UltimateL_WoodinGHPrincipalExit

/-! A solution on an ordinal alphabet at most κ is incompatible with
an unpresented principal point. More generally a single low solution
on either side forces a common model for every first failure. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ x f g I A S Y E D H B U β : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)

variable {C T V P : M.Domain}

include real ad dc th finite mn ok small bad idx xr in
theorem gh_presented_principal_of_signed_exit
    (principal : GhPrincipalPoint Z R θ I x A S)
    (er : M.MemberSubset E R) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i))
    (lev : GhLevelUnion Z w R θ κ H) (red : GhSignedReducible Z R I E H) :
    GhPresented Z w R θ A := by
  obtain ⟨B,T,_,br,bp,t,_,_,_,_,root⟩ :=
    gh_signed_exit_generator Z real ad dc th finite mn ok small bad idx xr er φ cl yes lev red
  exact (gh_principal_presented_iff_good_seed Z real ad dc th finite principal).mpr
    ⟨B,T,bp,br,t,decode,decode_closed,root⟩

include real ad dc th finite mn ok small bad idx xr in
theorem gh_omitted_principal_forces_long_tree
    (principal : GhPrincipalPoint Z R θ I x A S) (miss : ¬ GhPresented Z w R θ A)
    (er : M.MemberSubset E R) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i))
    (op : M.IsOrdinal P) (proj : GhOrdinaryProjection Z w P E) : M.mem κ P := by
  rcases KP.ordinal_trichotomy_l K ok op with eq|lt|gt
  · subst P
    have self := (gh_signed_iff_either_reduces Z real finite er).mpr
      (.inl (reduces_refl Z real (A:=E)))
    exact (miss (gh_presented_principal_of_signed_exit Z real ad dc th finite mn ok small bad idx
      xr principal er φ cl yes (gh_level_union_of_projection Z real ad dc th ok small bad er proj) self)).elim
  · exact lt
  have ep := (gh_exit_short_cover Z real ad dc th ok small bad gt).2 E er proj
  obtain ⟨V,v⟩ := seed_exists Z E R
  exact (miss ((gh_principal_presented_iff_good_seed Z real ad dc th finite principal).mpr
    ⟨E,V,ep,er,v,φ,cl,gh_actual_named_original_root Z real dc th er v xr idx er
      (v.contains_left Z) φ cl yes⟩)).elim

include ok small bad in
set_option maxHeartbeats 1500000 in
theorem gh_low_solution_common_model (gap : GhIndexedGap Z w R θ I x f g)
    (er : M.MemberSubset E R) (φ : Formula 1 2) (cl : φ.FreeClosed)
    (yes : Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i))
    (lev : GhLevelUnion Z w R θ κ H) (red : GhSignedReducible Z R I E H) :
    ∃ B S C T, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ Seed (M:=M) B R S ∧
      M.MemberSubset C R ∧ GhFixedGoal (M:=M) x f g C R ∧ ¬ GhPresented Z w R θ C ∧
      Seed (M:=M) C R T ∧ (∀ z, La_d S z ↔ La_d T z) ∧
      (∀ U V, GhLevelUnion Z w R θ κ U → ¬ GhPresented Z w R θ U → Seed (M:=M) U R V →
        ∀ z, La_d S z ↔ La_d V z) ∧
      (∀ U V, M.MemberSubset U R → Seed (M:=M) U R V → ¬ GhPresented Z w R θ U →
        ∀ z, La_d S z → La_d V z) ∧
      (∀ U V, GhPresented Z w R θ U → Seed (M:=M) U R V → ∀ z, La_d V z → La_d S z) := by
  obtain ⟨B,S,_,br,bp,seed,_,_,_,_,root⟩ :=
    gh_signed_exit_generator Z gap.real gap.ad gap.dc gap.theta gap.finite gap.minimum
      ok small bad gap.idx gap.xr er φ cl yes lev red
  obtain ⟨C,cr,cs,pass⟩ :=
    (gh_named_original_root_iff_alternative_graph Z gap.real gap.dc gap.theta br seed
      gap.xr gap.idx decode decode_closed).mp root
  have cp : ¬ GhPresented Z w R θ C := fun p => gap.miss ⟨decode,decode_closed,C,pass,p⟩
  obtain ⟨T,t⟩ := seed_exists Z C R
  have inside {D F A} (dr : M.MemberSubset D R) (f : Seed (M:=M) D R F)
      (np : ¬ GhPresented Z w R θ D) (ap : GhPresented Z w R θ A) : La_d F A := by
    have ar : M.MemberSubset A R := by
      obtain ⟨_,_,_,_,_,_,read⟩ := ap
      exact fun y h => ((read y).mp h).1
    have lower := gh_wadge_strict_of_not_reverse Z gap.real gap.finite
      (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) ar dr
      (fun le => np (gh_presented_down Z gap.real gap.ad gap.dc gap.theta gap.finite ap le))
    exact gh_real_set_in_seed_of_signed Z gap.real gap.finite f ar
      ((gh_signed_iff_either_reduces Z gap.real gap.finite ar).mpr (.inl lower.1))
  have up (z : M.Domain) : La_d T z → La_d S z := gh_real_seed_monotone_param Z seed cs t
  have down U V (ur : M.MemberSubset U R) (v : Seed (M:=M) U R V)
      (np : ¬ GhPresented Z w R θ U) (z : M.Domain) : La_d S z → La_d V z :=
    gh_real_seed_monotone_param Z v (inside ur v np bp) seed
  refine ⟨B,S,C,T,br,bp,seed,cr,pass,cp,t,fun z => ⟨down C T cr t cp z,up z⟩,?_,down,?_⟩
  · intro U V levels np v z
    have ut := gh_exit_union_in_every_omitted_seed Z gap.real gap.ad gap.dc gap.theta gap.finite
      gap.minimum ok small bad cr t cp levels
    obtain ⟨_,_,law⟩ := levels
    exact ⟨down U V (fun y h => ((law y).mp h).1) v np z,gh_real_seed_monotone_param Z seed (up U ut) v⟩
  intro U V p v z
  exact gh_real_seed_monotone_param Z seed (up U (inside cr t cp p)) v

#print axioms gh_presented_principal_of_signed_exit
#print axioms gh_omitted_principal_forces_long_tree
#print axioms gh_low_solution_common_model
end UltimateL.Intro.RankMarker
