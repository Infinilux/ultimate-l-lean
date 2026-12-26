import UltimateL_WoodinGHReadyUniformTail
import UltimateL_WoodinGHClubReady
import UltimateL_WoodinGHJensenBelowExit
import UltimateL_WoodinGHOriginalColumn

/-! A positive original reading at the first failed union already suffices.
The top need not be Ready. Only this one real is reflected. -/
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

include real ad dc th ok small bad idx xr in
theorem gh_decoder_at_first_exit
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (pres : GhPresented Z w R θ A)
    (level : Ja_d (M:=M) S κ U) (top : GhNativeRootDecoder (M:=M) U x decode) :
    GhDecoderWitness Z w R θ (fun i => [x,f,g].get i) := by
  have lim := gh_exit_limit Z real ad dc th ok small bad
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive level.2
  have su := gh_club_seed_inside Z lim level
  have ru : M.mem R U := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tr S su R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  obtain ⟨_,_,wu,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim level) ru
  obtain ⟨a,ak,tail⟩ := gh_root_on_ready_tail Z lim seed.transitive level real.1 wu top
  obtain ⟨b,T,bk,ab,jt,tt,st,ready⟩ :=
    gh_club_ready_at_exit Z real ar seed ad dc th ok small bad a ak
  obtain ⟨V,jv,_,⟨sv,rv⟩,root⟩ := tail b bk ab T jt tt st ready
  exact gh_original_decoder_below_first_exit Z real ad dc th idx ok small bad ar seed pres
    xr bk jv sv rv root

private theorem gh_original_eval_in_layer
    (tr : M.TransitiveSet Y) (hx : M.mem x Y) {q : M.Domain} (qy : M.mem q Y)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (law : ∀ y, M.mem y Y → ∀ z,
      (Formula.satisfies (((⟨fun i => [q,z].get i,fun _ => q⟩ : Env M 2).push y).push Y)
        (lr_rel_m φ .newest (fun i => .bound i.succ.castSucc)) ↔ y = x)) :
    let N := rt_model_l Y ⟨⟨x,hx⟩⟩
    let v : N.Domain := ⟨q,qy⟩
    let r : N.Domain := ⟨x,hx⟩
    Formula.satisfies (⟨Fin.cases r (fun _ => v),fun _ => v⟩ : Env N 2) φ := by
  let ny : Nonempty {v // M.mem v Y} := ⟨⟨x,hx⟩⟩
  let L := rt_model_l Y ny
  let a : L.Domain := ⟨x,hx⟩
  let t : L.Domain := ⟨q,qy⟩
  exact (sc_relative_sat_l tr ny φ cl
    (⟨Fin.cases a (fun _ => t),fun _ => t⟩ : Env L 2)
    (((⟨fun i => [q,q].get i,fun _ => q⟩ : Env M 2).push x).push Y)
    .newest (fun i => .bound i.succ.castSucc) rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))).mp ((law x hx q).mpr rfl)

include real in
theorem gh_original_seed_native (orig : GhOriginalSeed (M:=M) R x A S Y) :
    GhNativeRootDecoder (M:=M) Y x decode := by
  have ry := orig.members.2.2
  obtain ⟨_,_,tr,_,⟨_,lim,lev,_⟩,hx,q,_,qy,law⟩ := orig
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨_,_,wy,_⟩ := gh_rud_closed_real_core Z real rud ry
  apply (gh_fixed_hit_exists Z tr rud real.1 wy).mpr
  refine ⟨q,qy,hx,?_⟩
  exact gh_original_eval_in_layer tr hx qy decode decode_closed law

include real ad dc th ok small bad idx xr in
theorem gh_original_seed_above_exit
    (miss : ¬ GhDecoderWitness Z w R θ (fun i => [x,f,g].get i))
    (orig : GhOriginalSeed (M:=M) R x A S Y) (pres : GhPresented Z w R θ A) :
    M.mem κ Y := by
  have root := gh_original_seed_native Z real orig
  obtain ⟨ar,seed,_,⟨sy,ready⟩,⟨b,_,lev,height,_⟩,_⟩ := orig
  rcases KP.ordinal_trichotomy_l K ok lev.1 with eq|lt|gt
  · subst b
    exact (miss (gh_decoder_at_first_exit Z real ad dc th ok small bad idx xr ar seed pres lev root)).elim
  · exact ((height κ).mp lt).1
  · exact (miss (gh_original_decoder_below_first_exit Z real ad dc th idx ok small bad ar seed
      pres xr gt lev sy ready root)).elim

#print axioms gh_decoder_at_first_exit
#print axioms gh_original_seed_native
#print axioms gh_original_seed_above_exit
end UltimateL.Intro.RankMarker
