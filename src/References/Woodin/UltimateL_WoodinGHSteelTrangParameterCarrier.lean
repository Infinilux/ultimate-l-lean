import UltimateL_WoodinGHSCSCarrierSeparation
import UltimateL_WoodinGHNativeJensenZero
import UltimateL_WoodinGHPresentedPairLayer

/-! Steel–Trang, *AD⁺, Derived Models, and Σ₁-Reflection*, p. 1:
the reflection domain is the union of transitive carriers presented using
**two** Suslin/co-Suslin relations (equality of names and membership).
The parameter ℝ must be an element of such a carrier, not only a subset.
The actual Jensen seed for the empty generator supplies a common carrier.
No application of Σ₁ reflection is assumed or proved here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/-- Forget homogeneity on both sides, retaining actual trees for the coded
set and its complement in the full Baire space. This direction needs no
Suslin-to-homogeneous conversion. -/
theorem gh_two_suslin_of_presented {w R θ B : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (pos : GhPresented Z w R θ B) : GhTwoSuslin Z w R B := by
  obtainₛ N,neg := ⟪z ∈ R | z ∉ B⟫
  have pos' := pos
  obtain ⟨_,_,_,_,_,_,law⟩ := pos'
  have raw {Y : M.Domain} (h : GhRawHom Z w θ Y) :
      ∃ α, M.IsOrdinal α ∧ GhOrdinaryProjection Z w α Y := by
    obtain ⟨α,Q,_,H,T,_,_,small,_,pair,space,tree,_,_,_,read⟩ := h
    exact ⟨α,th.1.mem small,Q,H,T,pair,space,tree,read⟩
  obtain ⟨α,oa,pa⟩ := raw (gh_denormalize Z real ad dc th pos)
  obtain ⟨β,ob,pb⟩ := raw (gh_plain_complement Z real ad dc th pos neg).2
  exact ⟨fun z zb => ((law z).mp zb).1,N,α,β,neg,oa,pa,ob,pb⟩

/-- An actual quotient presentation of a transitive carrier, in the pairing
convention of the marked decoder. For any two names their encoded pair
reads exactly equality, respectively membership, of their decoded values.
Neither the decoding map nor a section is required to be Suslin. -/
def GhSteelTrangCarrier (w R f g T : M.Domain) : Prop :=
  ∃ P F D B, Wc_map_d R P T F ∧ GhTwoSuslin Z w R D ∧ GhTwoSuslin Z w R B ∧
    (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F →
      (Rd_entry_d a b P ↔ M.mem u v)) ∧
    (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c B) ∧
    (∀ a b c u v, Rd_entry_d a u F → Rd_entry_d b v F → GhCodePair w f g a b c →
      (M.mem c D ↔ u = v))

theorem gh_steel_trang_carrier_of_native {w R θ f g T : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    (native : GhNativeCarrier Z w R θ f g T) : GhSteelTrangCarrier Z w R f g T := by
  obtain ⟨B,P,F,pres,wc,read,edge,_⟩ := native
  let rel := fun a b : M.Domain => Rd_entry_d a b P
  have ep : GhBinaryTest Z w R θ rel := gh_presented_edges_pc Z real ad dc th pres read
  have eqp : GhBinaryTest Z w R θ (GhAdjEq (M:=M) R rel) :=
    @gh_adj_eq_pointclass _ Z w R θ real ad dc th rel @ep
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  obtain ⟨D,pd,hit⟩ := gh_pc_paired_image Z real ad dc th co
    (gh_pc_unconditional_top Z real ad dc th) (Q := GhAdjEq (M:=M) R rel) @eqp f g
  refine ⟨P,F,D,B,wc,gh_two_suslin_of_presented Z real ad dc th pd,
    gh_two_suslin_of_presented Z real ad dc th pres,edge,read,?_⟩
  intro a b c u v au bv code
  have rf y (yr : M.mem y R) := fn0_of_function_l K ((real.2 y).mp yr)
  have ar := (wc.function.bound_l au).1
  have br := (wc.function.bound_l bv).1
  have val := gh_adj_eq_value Z wc edge au bv
  constructor
  · intro cd
    obtain ⟨s,sr,t,tr,pair,eq⟩ := (hit c code.1).mp cd
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf a ar) (rf b br) (rf s sr) (rf t tr) code pair
    exact val.mp eq
  · intro uv
    exact (hit c code.1).mpr ⟨a,ar,b,br,code,val.mpr uv⟩

/-- The empty-generator seed gives a single actual member of the
Steel–Trang family containing R as an element and all reals as elements
(hence every requested real parameter x,f,g). -/
theorem gh_steel_trang_real_parameter_carrier {w R θ f g : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g) :
    ∃ T, M.mem R T ∧ M.MemberSubset R T ∧ GhSteelTrangCarrier Z w R f g T := by
  obtain ⟨A,empty⟩ := KP.exists_empty K
  obtain ⟨T,seed⟩ := seed_exists Z A R
  obtain ⟨_,_,_,_,native⟩ := gh_presented_relative_jensen_zero Z real ad dc th idx
    (fun z za => (empty z za).elim) seed (gh_presented_empty Z real ad dc th empty)
  obtain ⟨p,hp,tc⟩ := seed
  have rt : M.mem R T := tc.1 p tc.2.1 R ((hp R).mpr (.inr rfl))
  exact ⟨T,rt,tc.1 R rt,gh_steel_trang_carrier_of_native Z real ad dc th idx native⟩

#print axioms gh_two_suslin_of_presented
#print axioms gh_steel_trang_carrier_of_native
#print axioms gh_steel_trang_real_parameter_carrier
end UltimateL.Intro.RankMarker
