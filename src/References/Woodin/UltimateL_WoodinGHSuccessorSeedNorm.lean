import UltimateL_WoodinGHHartogsRead
import UltimateL_WoodinGHShortExitRoot

/-! If a full-real seed has a genuine norm onto an infinite cardinal λ,
then it has a norm onto the *ambient* Hartogs(λ). This uses exterior coding
of all well-orders on subsets of λ; no absoluteness of the successor cardinal
nor internal DC or AD is postulated. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 2200000 in
theorem gh_hartogs_norm_in_same_seed {w R B S ν κ F : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (t : Seed (M:=M) B R S)
    (card : M.IsInfiniteCardinal J w ν) (hart : M.IsHartogsNumber J κ ν)
    (named : La_d S F) (fn : M.IsSetFunctionFromTo J F R ν) (onto : M.IsSetSurjectiveOnto J F R ν) :
    ∃ G, La_d S G ∧ M.IsSetFunctionFromTo J G R κ ∧ M.IsSetSurjectiveOnto J G R κ := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let k := ZF.modelsKP W
  let I := kp_pair_l k
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z t.transitive).inj,(la_inner_l Z t.transitive).full⟩
  let a : L.Domain := ⟨ν,la_ordinal_l S (ZF.models_kpi_l Z) t.transitive card.1.1⟩
  let κ' : L.Domain := ⟨κ,la_ordinal_l S (ZF.models_kpi_l Z) t.transitive hart.1⟩
  let F' : L.Domain := ⟨F,named⟩
  let r := t.real Z
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W (la_inner_l Z t.transitive) (r:=r) real
  obtain rfl : w=e.map v := ((image_omega_kp_l e.map e.inj e.full W K hv.1).eq_l Z.1 real.1).symm
  have ca : L.IsCardinal I a := KP.kp_cardinal_reflect_l k K e.map e.inj e.full card.1
  have vs : M.MemberSubset (e.map v) ν := by
    rcases KP.ordinal_trichotomy_l K (real.1.isOrdinal K) card.1.1 with eq|lt|gt
    · exact eq ▸ fun _ => id
    · exact card.1.1.transitive.memberSubset lt
    · exact False.elim ((ZF.omega_cardinal_l J Z real.1).2 ν gt (ZF.equinumerous_of_cardinalLessOrEqual Z J
        (ZF.exists_inclusionInjection Z J ((real.1.isOrdinal K).transitive.memberSubset gt)) card.2))
  have inf : L.IsInfiniteCardinal I v a := ⟨ca,ZF.exists_inclusionInjection W I (fun i iv => vs i.val iv)⟩
  obtain ⟨j,inj,_⟩ := ZF.exists_identityBijection W I a
  obtain ⟨Q,pq⟩ := ZF.exists_cartesianProduct W I a a
  obtain ⟨d,si⟩ := ZF.infinite_product_l I W hv.1 inf ⟨j,inj⟩ ⟨j,inj⟩ pq
  have bigQ : M.IsCartesianProduct J (e.map Q) ν ν := image_product_l e.map e.inj e.full pq
  obtain ⟨P,A,_pd,af,ac⟩ := gh_ambient_subset_chart_in_full_model Z W e (w:=v) (R:=r) (η:=a) (f:=F') real ad card.1.1 fn onto inj
  obtain ⟨T,C,pt,cf,cc⟩ := gh_ambient_subset_chart_in_full_model Z W e (w:=v) (R:=r) (η:=a) (f:=F') real ad card.1.1 fn onto si
  obtain ⟨id,idf,_⟩ := ZF.exists_identityBijection Z J ν
  have nκ : M.mem ν κ := (hart.2 ν card.1.1).mpr ⟨id,idf⟩
  obtain ⟨G,gf,read⟩ := gh_bounded_hartogs_reader W (κ:=κ') (z:=a) hv af cf nκ
  have edges := image_entry_iff_l e.map e.inj e.full (KP.exists_pair k) Z.1
  refine ⟨e.map G,G.property,image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full gf,?_⟩
  intro i ik
  obtain ⟨b,bi,rfl⟩ := (e.full κ' i).mp ik
  have ob := hart.1.mem ik
  obtain ⟨h,bi'⟩ := (hart.2 _ ob).mp ik
  obtain ⟨D,E,sd,rel,wo,type⟩ := ZF.exists_wellOrderRealization_of_ordinalInjection Z J ob bi'
  have eqSub : M.MemberSubset E (e.map Q) := by
    intro p pp
    obtain ⟨x,y,xy⟩ := rel.1 p pp
    obtain ⟨xd,yd⟩ := rel.2 x y ⟨p,xy,pp⟩
    exact (bigQ _).mpr ⟨x,sd x xd,y,sd y yd,xy⟩
  obtain ⟨D',u,rfl,ur,uD⟩ := ac D sd
  obtain ⟨E',z,rfl,zr,zE⟩ := cc E eqSub
  have rel' : L.IsSetRelation I E' := by
    intro p pp
    obtain ⟨x,_,y,_,eq⟩ := (pq p).mp ((pt _).mp (cf.output_mem_of_pairMember zE) p pp)
    exact ⟨x,y,eq⟩
  have innerWo := wellorder_reflect_l k K e.map e.inj e.full rel' wo
  obtain ⟨δ,it,_⟩ := ZF.wellOrderType_existsUnique W I innerWo
  have ot := wellorder_type_image_l k K e.map e.inj e.full it
  obtain ⟨_,_,un⟩ := ZF.wellOrderType_existsUnique Z J wo
  obtain rfl : δ=b := e.inj ((un _ ot).trans (un _ type).symm)
  obtain ⟨p,pr,pair⟩ := gh_split_pair W hv ur zr
  exact ⟨e.map p,e.mem.mpr pr,(edges p δ G).mp (read _ _ pr bi ⟨u,ur,z,zr,pair,D',E',uD,zE,innerWo,it⟩)⟩

#print axioms gh_hartogs_norm_in_same_seed
end UltimateL.Intro.RankMarker
