import UltimateL_WoodinGHOrdinalGamePullback
import UltimateL_WoodinGHSmallCharts
import UltimateL_WoodinGHRealDC

/-! The partition proof for ordinal games uses dependent choice on P(κ).
For κ < Θ, do not replace DC_R by unrestricted DC: descend a literal
real-coded chain through the Moschovakis powerset chart. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Every serial relation on any family of subsets of a set of size ≤κ
has an actual internal ω-chain from the specified member. The only choice
premise is the same statement for subcarriers of the reals. -/
theorem gh_ordinal_dc_small_powerset {w R θ κ D X L a : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ) (kt : M.mem κ θ)
    (dcR : ∀ U S r : M.Domain, M.MemberSubset U R → M.mem r U →
      (∀ x, M.mem x U → ∃ y, M.mem y U ∧ Rd_entry_d x y S) → ∃ G, Dc_chain_d J w U S r G)
    (small : M.CardinalLessOrEqual J D κ) (family : ∀ x, M.mem x X → M.MemberSubset x D)
    (ha : M.mem a X) (more : ∀ x, M.mem x X → ∃ y, M.mem y X ∧ Rd_entry_d x y L) :
    ∃ F, Dc_chain_d J w X L a F := by
  obtain ⟨G,g,onto⟩ := gh_small_powerset Z real th ad kt small
  obtainₛ U,use := ⟪r ∈ R | ∃ x ∈ X, rd_entry0_sat_l(r,x,G)⟫
  obtainₛ S,_sr,e := ⟪r,s ∈ U | ∃ x ∈ X, ∃ y ∈ X, rd_entry0_sat_l(r,x,G) ∧ rd_entry0_sat_l(s,y,G) ∧
    rd_entry0_sat_l(x,y,L)⟫ using J
  have next (r) (rU : M.mem r U) : ∃ s, M.mem s U ∧ Rd_entry_d r s S := by
    obtain ⟨_,x,xX,rx⟩ := (use r).mp rU
    obtain ⟨y,yX,xy⟩ := more x xX
    obtain ⟨s,sR,sy⟩ := onto y (family y yX)
    have sU := (use s).mpr ⟨sR,y,yX,sy⟩
    exact ⟨s,sU,(e r s).mpr ⟨rU,sU,x,xX,y,yX,rx,sy,xy⟩⟩
  obtain ⟨r,rR,ra⟩ := onto a (family a ha)
  obtain ⟨C,cf,first,step⟩ := dcR U S r (fun u hu => ((use u).mp hu).1)
    ((use r).mpr ⟨rR,a,ha,ra⟩) next
  obtainₛ (point) F,ff,read := ⟪i ∈ w ↦ x ∈ X | ∃ t ∈ U, rd_entry0_sat_l(i,t,C) ∧ rd_entry0_sat_l(t,x,G)⟫ using J
  case value =>
    intro i iw
    obtain ⟨v,vU,iv⟩ := cf.2.2 i iw
    obtain ⟨_,x,xX,vx⟩ := (use v).mp vU
    refine ⟨x,xX,⟨v,vU,iv,vx⟩,?_⟩
    rintro y ⟨v',_,iv',vy⟩
    obtain rfl := cf.1.2 i v v' iv iv'
    exact g.2 v x y vx vy
  refine ⟨F,ff,?_,?_⟩
  · intro n emp
    have nr := first n emp
    exact (read n a).mpr ⟨cf.input_mem_of_pairMember nr,r,(use r).mpr ⟨rR,a,ha,ra⟩,nr,ra⟩
  · intro i j x y succ ix jy
    obtain ⟨_,v,_vU,iv,vx⟩ := (read i x).mp ix
    obtain ⟨_,z,_zU,jz,zy⟩ := (read j y).mp jy
    obtain ⟨_,_,x',_,y',_,vx',zy',xy⟩ := (e v z).mp (step i j v z succ iv jz)
    exact (g.2 v x x' vx vx') ▸ (g.2 z y y' zy zy') ▸ xy

/-- The exact DC(P(κ)) used by the KKMW ordinal-game argument holds in a
full-real AD submodel of a ZFC host whenever κ is below that model's Θ. -/
theorem gh_ordinal_dc_power_in_full_model {V : Structure.{0}} (C : V.Models ZFC) (e : FullMap M V)
    {w R θ κ P L a : M.Domain} (real : Baire_d J w R)
    (full : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (e.map w) (e.map R))
    (ad : AD_d J) (th : Theta J R θ) (kt : M.mem κ θ) (pow : M.IsPowerSetOf P κ)
    (ha : M.mem a P) (more : ∀ x, M.mem x P → ∃ y, M.mem y P ∧ Rd_entry_d x y L) :
    ∃ F, Dc_chain_d J w P L a F :=
  gh_ordinal_dc_small_powerset Z real ad th kt
    (fun _ _ _ h hr next => gh_dc_of_full_reals Z C e real full h hr next)
    (ZF.exists_inclusionInjection Z J (fun _ h => h)) (fun x hx => (pow x).mp hx) ha more

#print axioms gh_ordinal_dc_small_powerset
#print axioms gh_ordinal_dc_power_in_full_model
end UltimateL.Intro.RankMarker
