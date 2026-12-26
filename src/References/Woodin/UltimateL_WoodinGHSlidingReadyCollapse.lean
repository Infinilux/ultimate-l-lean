import UltimateL_WoodinGHSlidingReadyCore
import UltimateL_WoodinGHClubBasis

/-! Collapse the actual directed hull after its two Jensen clauses
are established. The collapse preserves the seed, all members of
the seed, and the very same omega. The basis is built after collapse
at the resulting actual limit Jensen height. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "K₁" => ZF.models_kpi_l Z
local_alias "J" => kp_pair_l K

include Z in
private theorem omega_subset_seed {w R S : M.Domain} (real : Baire_d J w R)
    (trS : M.TransitiveSet S) (rs : M.mem R S) :
    M.MemberSubset w S := by
  obtain ⟨r,rr⟩ := baire_nonempty_l J Z real
  intro n nw
  obtain ⟨a,_,q,hq,hqr⟩ := ((real.2 r).mp rr).2.2 n nw
  obtain ⟨u,uq,nu⟩ := (kpair_union_l M hq n).mpr (.inl rfl)
  exact trS u (trS q (trS r (trS R rs r rr) q hqr) u uq) n nu

set_option maxHeartbeats 1400000 in
theorem gh_sliding_ready_collapse {w R A S β U H : M.Domain}
    (real : Baire_d J w R) (seed : Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal β) (up : Ja_d S β U)
    (sU : M.mem S U) (ready : GhReadyAt (M:=M) S U sU)
    (sub : M.MemberSubset H U) (sH : M.mem S H)
    (all : M.MemberSubset S H) (wH : M.mem w H)
    (cover : GhSlidingQueryCover S β U H ghSlidingReadyQueries) :
    ∃ T L, M.TransitiveSet T ∧ Mc_iso_d (M:=M) H T L ∧
      (∀ y, M.mem y S → Rd_entry_d y y L) ∧ Rd_entry_d S S L ∧ Rd_entry_d w w L ∧
      ∃ sT : M.mem S T, GhReadyAt (M:=M) S T sT ∧ Rd_closed_d T := by
  have trS := seed.transitive
  have rs : M.mem R S := by
    obtain ⟨p,pr,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl))
  have ws := omega_subset_seed Z real trS rs
  obtain ⟨ext,core,values⟩ := gh_sliding_ready_core Z lim trS up sU ready sub sH cover
  obtain ⟨T,L,tt,iso,read⟩ := mc_collapse_l K₁ ext
  have copy := iso.bijection_l K
  have fixed y (ys : M.mem y S) : Rd_entry_d y y L := by
    obtain ⟨z,_,yz⟩ := copy.1.1.2.2 y (all y ys)
    have eq := mc_fixed_transitive_l K₁ trS all ys ((read y z).mp yz).2
    exact eq.symm ▸ yz
  obtain ⟨t,ht,st⟩ := copy.1.1.2.2 S sH
  have hs := mc_fixed_subset_l K₁ trS all (show M.MemberSubset S S from fun _ => id) ((read S t).mp st).2
  subst t
  obtain ⟨b,wb,win⟩ := copy.1.1.2.2 w wH
  have ew := mc_fixed_subset_l K₁ trS all ws ((read w b).mp win).2
  subst b
  let hn : Nonempty {y // M.mem y H} := ⟨⟨S,sH⟩⟩
  let tn : Nonempty {y // M.mem y T} := ⟨⟨S,ht⟩⟩
  let ρ : Env (rt_model_l H hn) 1 := ⟨fun _ => ⟨S,sH⟩,fun _ => ⟨S,sH⟩⟩
  let η : Env (rt_model_l T tn) 1 := ⟨fun _ => ⟨S,ht⟩,fun _ => ⟨S,ht⟩⟩
  have exH : Extensional (rt_model_l H hn) := ⟨fun a b same => Subtype.ext
    (ext a.val a.property b.val b.property (fun y hy => same ⟨y,hy⟩))⟩
  have exT := rt_model_ext_l Z.1 tt tn
  have transport (φ : Formula 1 1) (cl : φ.FreeClosed) :
      Formula.satisfies ρ φ ↔ Formula.satisfies η φ :=
    iso.toMc_map_d.formula_l hn tn φ cl ρ η (fun _ => st)
  have tCore : JensenReady_d (M:=rt_model_l T tn) ⟨S,ht⟩ :=
    (jensenReady_sat_l exT η .newest).mp
      ((transport _ (jensenReady_m_freeClosed _ rfl)).mp ((jensenReady_sat_l exH ρ .newest).mpr core))
  have tValues : AllJensenValues_d (M:=rt_model_l T tn) ⟨S,ht⟩ :=
    (allJensenValues_sat_l exT η .newest).mp
      ((transport _ (allJensenValues_m_freeClosed _ rfl)).mp ((allJensenValues_sat_l exH ρ .newest).mpr values))
  obtain ⟨γ,limit,ords,lev⟩ := jensen_ready_limit_height Z tt ht tCore
  have wg : M.mem w γ := (ords w).mpr ⟨wb,real.1.isOrdinal K⟩
  have basis := gh_club_basis_ready Z real limit trS lev wg rs ht
  exact ⟨T,L,tt,iso,fixed,st,win,ht,⟨tCore,tValues,basis⟩,plain_jensen_limit_rud Z limit lev⟩

#print axioms gh_sliding_ready_collapse
end UltimateL.Intro.RankMarker
