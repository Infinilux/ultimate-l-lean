import UltimateL_WoodinKWPathTail
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! Realization of the degree sequence in the very same quotient
extension, via the actual generic set rather than an external sequence
or a guessed path. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w D U S E P O : M.Domain} (f : GhKWFrame Z w D U S E P O)
set_option maxHeartbeats 2600000
variable {G : M.Domain → Prop} (gen : Generic_d M P O P G)
variable {V : Structure.{0}} (L : V.Models ZF) (j : FullMap M V)
local_alias "IV" => kp_pair_l (ZF.modelsKP L)
include f gen

include L in
theorem gh_kw_path_image_set {H : V.Domain} (points : ∀ x, V.mem x H ↔ ∃ p, G p ∧ j.map p = x) :
    ∃ T, Fn0_d (j.map w) (j.map D) T ∧
      ∀ i d, Rd_entry_d (j.map i) (j.map d) T ↔ GhKWPathRow (M:=M) G i d := by
  have image := image_entry_iff_l j.map j.inj j.full (KP.exists_pair K) L.1
  have up {i d : M.Domain} (row : GhKWPathRow (M:=M) G i d) :
      ∃ p, V.mem p H ∧ ∃ t F, KPair_d V p t F ∧ Rd_entry_d (j.map i) (j.map d) t := by
    obtain ⟨p,pg,t,F,pt,id'⟩ := row
    exact ⟨j.map p,(points _).mpr ⟨p,pg,rfl⟩,j.map t,j.map F,image_kpair_l j.map j.full pt,
      (image _ _ _).mp id'⟩
  have down {i : M.Domain} {y : V.Domain} (hit : ∃ p, V.mem p H ∧
      ∃ t F, KPair_d V p t F ∧ Rd_entry_d (j.map i) y t) :
      ∃ d, GhKWPathRow (M:=M) G i d ∧ j.map d = y := by
    obtain ⟨p,ph,t,F,pt,iy⟩ := hit
    obtain ⟨q,qg,rfl⟩ := (points p).mp ph
    obtain ⟨s,ss,X,_,sq⟩ := (f.cond q).mp (gen.proper q qg).1
    obtain ⟨rfl,rfl⟩ := kpair_injective_l V pt (image_kpair_l j.map j.full sq)
    obtain ⟨n,_,fn⟩ := (f.word _).mp ss
    have fn' := KP.kp_function_from_to_image_l K (ZF.modelsKP L) j.map j.inj j.full fn
    obtain ⟨d,_,rfl⟩ := (j.full D _).mp (fn'.output_mem_of_pairMember iy)
    exact ⟨d,⟨q,qg,s,X,sq,(image _ _ _).mpr iy⟩,rfl⟩
  let W := j.map w
  let A := j.map D
  obtainₛ (point) T,tf,read := ⟪a ∈ W ↦ b ∈ A |
    ∃ p ∈ H, ∃ t F, kpair0_sat_l(p,t,F) ∧ rd_entry0_sat_l(a,b,t)⟫ using IV
  case value =>
    intro x xw
    obtain ⟨i,iw,rfl⟩ := (j.full w _).mp xw
    obtain ⟨p,pg,t,F,d,pair,id'⟩ := gh_kw_generic_coordinate Z f gen iw
    have row : GhKWPathRow (M:=M) G i d := ⟨p,pg,t,F,pair,id'⟩
    refine ⟨j.map d,j.mem.mpr (gh_kw_path_domain Z f gen row).2,up row,?_⟩
    intro y yh
    obtain ⟨d',row',rfl⟩ := down yh
    exact congrArg j.map (gh_kw_path_unique Z f gen row row')
  refine ⟨T,fn0_of_function_l (ZF.modelsKP L) tf,fun i d => ⟨?_,?_⟩⟩
  · intro id'
    obtain ⟨d',row,eq⟩ := down ((read _ _).mp id').2
    exact j.inj eq ▸ row
  · intro row
    exact (read _ _).mpr ⟨j.mem.mpr (gh_kw_path_domain Z f gen row).1,up row⟩

theorem gh_kw_path_value_set (e : FullMap M (extension_l M Z P O P G))
    (old : ∀ a, Gval_d M P O P G a (e.map a)) :
    ∃ T, Fn0_d (e.map w) (e.map D) T ∧
      ∀ i d, Rd_entry_d (e.map i) (e.map d) T ↔ GhKWPathRow (M:=M) G i d := by
  obtain ⟨H,law,_⟩ := Generic_d.value_set_l Z f.preorder gen e.map old
  exact gh_kw_path_image_set Z f gen (preserves_zf_l f.preorder Z gen) e law

#print axioms gh_kw_path_image_set
#print axioms gh_kw_path_value_set
end UltimateL.Intro.RankMarker
