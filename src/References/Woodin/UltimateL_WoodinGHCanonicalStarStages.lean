import UltimateL_WoodinGHRealWordRoutes
import UltimateL_WoodinRemark44JensenCover
/-! The star-pair name system as a single internal deterministic iteration.
No sequence of externally chosen name maps, even in a nonstandard model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g h C S F : M.Domain} (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (hr : M.mem h R) (hg : h ≠ g)

set_predicate GhStarStep / ghStarStep_m (w R f g h S F a z) in M :=
  ⟪∃ p ∈ R, (GhOldRoute(w,R,f,g,h,a,p) ∧ rd_entry0_sat_l(p,z,F)) ∨
    (GhCodePair(w,f,g,p,g,a) ∧ ∃ y, rd_entry0_sat_l(p,y,F) ∧ pair_sat_l(z,S,y))⟫

include real idx hr hg in
theorem gh_star_step_function
    (closed : ∀ x, M.mem x C → ∃ z, M.mem z C ∧ Pair_d M z S x)
    (fn : M.IsSetFunctionFromTo J F R C) :
    ∃ H, M.IsSetFunctionFromTo J H R C ∧ ∀ a z,
      Rd_entry_d a z H ↔ M.mem a R ∧ GhStarStep (M := M) w R f g h S F a z := by
  let val (i : Bool) (p z : M.Domain) := if i then ∃ y, Rd_entry_d p y F ∧ Pair_d M z S y else Rd_entry_d p z F
  have parse a z : GhStarStep (M := M) w R f g h S F a z ↔
      ∃ i : Bool, ∃ p, M.mem p R ∧ GhAdjRoute (M := M) w R f g h i a p ∧ val i p z := by
    constructor
    · rintro ⟨p,pr,⟨r,v⟩|⟨r,v⟩⟩
      · exact ⟨false,p,pr,r,v⟩
      · exact ⟨true,p,pr,r,v⟩
    · rintro ⟨i,p,pr,r,v⟩; cases i
      · exact ⟨p,pr,Or.inl ⟨r,v⟩⟩
      · exact ⟨p,pr,Or.inr ⟨r,v⟩⟩
  obtainₛ (point) H,hf,how := ⟪a ∈ R ↦ z ∈ C | GhStarStep(w,R,f,g,h,S,F,a,z)⟫ using J
  case value =>
    intro a ar
    obtain ⟨i,p,pr,route⟩ := gh_route_total (w := w) f g h ar
    obtain ⟨y,yc,py⟩ := fn.2.2 p pr
    have ex : ∃ z, M.mem z C ∧ val i p z := by
      cases i
      · exact ⟨y,yc,py⟩
      · obtain ⟨z,zc,hz⟩ := closed y yc
        exact ⟨z,zc,y,py,hz⟩
    obtain ⟨z,zc,v⟩ := ex
    refine ⟨z,zc,(parse a z).mpr ⟨i,p,pr,route,v⟩,?_⟩
    intro t test
    obtain ⟨j,q,qr,rq,vq⟩ := (parse a t).mp test
    obtain ⟨rfl,rfl⟩ := gh_route_unique Z real idx hr hg pr qr route rq
    cases i
    · exact fn.1.2 p z t v vq
    · obtain ⟨y,py,zy⟩ := v
      obtain ⟨y',py',ty⟩ := vq
      obtain rfl := fn.1.2 _ _ _ py py'
      exact Z.1.eq_of_same_members _ _ fun k => (zy k).trans (ty k).symm
  exact ⟨H,hf,how⟩

include real idx hr hg in
theorem gh_canonical_star_stages
    (closed : ∀ x, M.mem x C → ∃ z, M.mem z C ∧ Pair_d M z S x)
    (fn : M.IsSetFunctionFromTo J F R C) :
    ∃ V K₁, M.IsSetFunctionFromTo J K₁ w V ∧
      (∀ H, M.mem H V ↔ M.IsSetFunctionFromTo J H R C) ∧
      (∀ e, (∀ a, ¬ M.mem a e) → Rd_entry_d e F K₁) ∧
      ∀ i j H H', M.SuccessorOf j i → Rd_entry_d i H K₁ → Rd_entry_d j H' K₁ →
        ∀ a z, Rd_entry_d a z H' ↔ M.mem a R ∧ GhStarStep (M := M) w R f g h S H a z := by
  obtain ⟨V,range⟩ := ZF.exists_functionSpace Z J R C
  obtainₛ (point) B,bfn,bread := ⟪H ∈ V ↦ H' ∈ V |
    Formula.satisfies_isRelation_iff(H') ∧
    (∀ a z, rd_entry0_sat_l(a,z,H') ↔ a ∈ R ∧ GhStarStep(w,R,f,g,h,S,H,a,z))⟫ using J
  case value =>
    intro H hv
    obtain ⟨H',hf,read⟩ := gh_star_step_function Z real idx hr hg closed ((range H).mp hv)
    exact ⟨H',(range _).mpr hf,⟨hf.1.1,read⟩,fun t ht =>
      hf.1.1.eq_of_pairMember_iff Z.1 ht.1 fun a z => (read a z).trans (ht.2 a z).symm⟩
  obtain ⟨L,lf,lzero,lsucc⟩ := ZFC.iterate_l J Z real.1 bfn ((range F).mpr fn)
  exact ⟨V,L,lf,range,lzero,fun i j H H' sj ih jh => ((bread H H').mp (lsucc i j H H' sj ih jh)).2.2⟩

#print axioms gh_canonical_star_stages
end UltimateL.Intro.RankMarker
