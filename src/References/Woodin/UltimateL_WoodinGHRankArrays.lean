import UltimateL_WoodinGHRankDecoder
import UltimateL_WoodinGHCodingLadders

/-! Every short array has a code. All offered representatives of
a used coordinate are forced to have its specified rank. -/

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

variable {A X h D S : M.Domain} (prod : M.IsCartesianProduct J X A ω)
    (inj : M.IsSetInjectionFromTo J h X γ)

variable (dec : GhReadRanks Z ω R H κ G U X h D)
    (choices : GhCoordinateChoices Z ω R γ G U)

include ok prod inj ranks dec choices tags in
theorem gh_array_decoder : GhDecoder (M := M) ω R κ A D := by
  constructor
  · intro x xr i ia n nw v w hv hw
    obtain ⟨p,pin⟩ := J.total i n
    have px := (prod p).mpr ⟨i,ia,n,nw,pin⟩
    obtain ⟨l,_,pl⟩ := inj.1.2.2 p px
    obtain ⟨vk,⟨y,yr,xy,yv⟩,low⟩ := (dec x p i n l xr px pin pl v).mp hv
    obtain ⟨wk,⟨z,zr,xz,zw⟩,small⟩ := (dec x p i n l xr px pin pl w).mp hw
    rcases ok.compare_eq_l Z.1 vk wk with eq|vw|wv
    · exact eq
    · exact (small ⟨y,yr,xy,v,vw,yv⟩).elim
    · exact (low ⟨z,zr,xz,w,wv,zw⟩).elim
  intro W B words fn
  obtainₛ Y,join := ⟪γ ∪ R⟫
  obtainₛ C,_cr,read := ⟪l,y ∈ Y | ∀ p i n d v, rd_entry0_sat_l(p,l,h) →
    kpair0_sat_l(p,i,n) → rd_entry0_sat_l(i,d,B) → rd_entry0_sat_l(n,v,d) → GhAtStage(H,y,v)⟫ using J
  have total l (lg : M.mem l γ) : ∃ y, M.mem y R ∧ Rd_entry_d l y C := by
    by_cases hit : ∃ p, Rd_entry_d p l h
    · obtain ⟨p,pl⟩ := hit
      obtain ⟨i,ia,n,nw,pin⟩ := (prod p).mp (inj.1.input_mem_of_pairMember pl)
      obtain ⟨d,dw,id⟩ := fn.2.1 i ia
      have step := (words d).mp dw
      obtain ⟨v,vk,nv⟩ := step.2.1 n nw
      obtain ⟨y,yr,hv⟩ := ranks.onto v vk
      refine ⟨y,yr,(read l y).mpr ⟨(join l).mpr (.inl lg),(join y).mpr (.inr yr),?_⟩⟩
      intro q j m d' z ql qjm jd mz
      obtain rfl := inj.2 q p l ql pl
      obtain ⟨rfl,rfl⟩ := J.injective qjm pin
      obtain rfl := (fn0_function_l K fn).1.2 _ _ _ jd id
      obtain rfl := (fn0_function_l K step).1.2 _ _ _ mz nv
      exact hv
    · exact ⟨a,tags.ar,(read l a).mpr ⟨(join l).mpr (.inl lg),(join a).mpr (.inr tags.ar),
        fun p _ _ _ _ pl => (hit ⟨p,pl⟩).elim⟩⟩
  obtain ⟨x,xr,hit,safe⟩ := choices C total
  refine ⟨x,xr,fun i d n v id nv => ?_⟩
  obtain ⟨ia,dw⟩ := fn.bound_l id
  obtain ⟨nw,vk⟩ := ((words d).mp dw).bound_l nv
  obtain ⟨p,pin⟩ := J.total i n
  have px := (prod p).mpr ⟨i,ia,n,nw,pin⟩
  obtain ⟨l,lg,pl⟩ := inj.1.2.2 p px
  have rank y (yr : M.mem y R) (g : GhOffers Z ω R G U x l y) : GhAtStage (M := M) H y v :=
    ((read l y).mp (safe l y lg yr g)).2.2 p i n d v pl pin id nv
  obtain ⟨y,yr,g⟩ := hit l lg
  refine (dec x p i n l xr px pin pl v).mpr ⟨vk,⟨y,yr,g,rank y yr g⟩,?_⟩
  rintro ⟨z,zr,m,j,jv,k⟩
  exact KP.mem_irrefl_d K v (ranks.unique z j v k (rank z zr m) ▸ jv)

#print axioms gh_array_decoder
end UltimateL.Intro.RankMarker
