import UltimateL_WoodinGHRequestBounds
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength

/-! The first request-closed rank is a regular cardinal.
The coding game offers representatives of the entries of a short
sequence; reflection bounds the ranks of those representatives. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ F a b t u T H κ : M.Domain} (real : Baire_d J ω R)
    (tags : GhTags (M := M) R a b t u)

variable {G P U γ : M.Domain} (resp : GhResponses (M := M) ω R P)
    (ad : AD_d J) (ranks : GhRanks (M := M) R κ H)
    (prior : GhPrior (M := M) R H γ G)
    (chart : GhUniform Z ω R γ G P a b t u U)

variable (ok : M.IsOrdinal κ) (refl : GhReflect (M := M) R H κ T)
    (tests : GhTests Z ω R θ P a b t u T) (ot : M.IsOrdinal θ) (kt : M.mem κ θ)

variable (lim : M.IsLimitOrdinal κ)
include real tags resp ad ranks refl tests ot kt lim

theorem gh_sequence_bound (gk : M.mem γ κ) {f} (fn : M.IsSetFunctionFromTo J f γ κ) :
    ∃ l, M.mem l κ ∧ ∀ i v, Rd_entry_d i v f → M.mem v l := by
  obtain ⟨G,g⟩ := gh_prior_exists Z R H γ
  obtain ⟨U,chart⟩ := gh_uniform_exists Z ω R γ G P a b t u
  have codes := gh_coordinate_choices Z real tags resp ad ranks g chart lim.1 gk
  obtainₛ W,w := ⟪γ ∪ R⟫
  obtainₛ A,_ar,read := ⟪i,y ∈ W | ∃ v, rd_entry0_sat_l(i,v,f) ∧ GhAtStage(H,y,v)⟫ using J
  have total i (ig : M.mem i γ) : ∃ y, M.mem y R ∧ Rd_entry_d i y A := by
    obtain ⟨v,vk,iv⟩ := fn.2.2 i ig
    obtain ⟨y,yr,h⟩ := ranks.onto v vk
    exact ⟨y,yr,(read i y).mpr ⟨(w i).mpr (.inl ig),(w y).mpr (.inr yr),v,iv,h⟩⟩
  obtain ⟨q,qr,hit,safe⟩ := codes A total
  have avail i (ig : M.mem i γ) : ∃ y, M.mem y R ∧ GhUnder (M := M) H κ y ∧
      GhOffers Z ω R G U q i y := by
    obtain ⟨y,yr,m⟩ := hit i ig
    obtain ⟨_,_,v,iv,h⟩ := (read i y).mp (safe i y ig yr m)
    exact ⟨y,yr,⟨v,fn.output_mem_of_pairMember iv,h⟩,m⟩
  obtain ⟨l,lk,bound⟩ := gh_offer_bound Z real tags ranks g chart refl tests ot kt lim gk qr avail
  refine ⟨l,lk,fun i v iv => ?_⟩
  have ig := fn.input_mem_of_pairMember iv
  obtain ⟨y,yr,⟨j,jl,h⟩,m⟩ := bound i ig
  obtain ⟨_,_,s,is',k⟩ := (read i y).mp (safe i y ig yr m)
  exact ((ranks.unique y j s h k).trans (fn.1.2 i s v is' iv)) ▸ jl

theorem gh_rank_regular : M.IsRegularCardinal J κ := by
  have bound := fun (γ : M.Domain) (gk : M.mem γ κ) f (fn : M.IsSetFunctionFromTo J f γ κ) =>
    gh_sequence_bound Z real tags resp ad ranks refl tests ot kt lim gk fn
  refine ⟨⟨lim.1,?_⟩,lim.hasCofinalOrdinalSequence_self Z J,?_⟩
  · rintro γ gk ⟨f,ff,onto⟩
    obtain ⟨l,lk,small⟩ := bound γ gk f ff.1
    obtain ⟨i,_,il⟩ := onto l lk
    exact KP.mem_irrefl_d K l (small i l il)
  · rintro γ ⟨f,cf⟩
    rcases KP.ordinal_trichotomy_l K lim.1 cf.2.1.1.1.1 with eq | kg | gk
    · exact .inl eq
    · exact .inr kg
    obtain ⟨l,lk,small⟩ := bound γ gk f cf.isSetFunctionFromTo
    obtain ⟨X,ran,un⟩ := cf.2.2.1.2.2
    obtain ⟨v,vx,lv⟩ := (un l).mp lk
    obtain ⟨i,iv⟩ := (ran v).mp vx
    exact (KP.mem_irrefl_d K l ((lim.1.mem lk).transitive v (small i v iv) l lv)).elim

#print axioms gh_sequence_bound
#print axioms gh_rank_regular
end UltimateL.Intro.RankMarker
