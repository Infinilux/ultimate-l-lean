import UltimateL_WoodinProductLevyRStar
import UltimateL_WoodinHomStarUnion

/-!
# Bounded-stage projection unions at singular limits

At cf(δ)=ω, an endpoint real need not be captured in a bounded
collapse. The correct identity is union of stage projections =
p[T] ∩ ℝ*, not necessarily p[T]. We prove it without any regularity
assumption on δ. The tree itself need only appear in the birth stage.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Levy.CheckedRows
open OrdinaryMeasures
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
variable (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable {e : FullMap M E} (eg : ∀ z, Gval_d M P U P G z (e.map z))
local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=δ) C e

include hi g eg in
/-- In the definition of a stage its inclusion is only full and agrees
on checks. It nonetheless agrees on each real with the inclusion
obtained by evaluating unchanged names. -/
theorem standard_of_stage (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    (s : Stage) {y : s.model.Domain} (fy : Fn0_d (s.j.map w) (s.j.map w) y) :
    StandardRStar Z w δ P U G (s.i.map y) := by
  obtain ⟨f,sq,vals⟩ := literal_prefix C s.low hi g e eg s.gen s.j s.ground hw
    (od.mem s.lt) (od.transitive.memberSubset s.lt) (fun _ => Iff.rfl)
  let t : Stage := { s with i := f, square := sq }
  let W := ZFC.models_zf_l s.zfc
  obtain ⟨B,cp⟩ := ZF.exists_cartesianProduct Z I w w
  have box := image_product_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W))
    s.j.map s.j.inj s.j.full cp
  have same : f.map y = s.i.map y := maps_on_checked_subsets s t ZE
    (FullMap.identity s.model) (fun _ => rfl) (B:=B) (fun a ha => (box a).mpr (fy.1 a ha))
  obtain ⟨τ,_,ty⟩ := value_name_l y
  exact ⟨s.α,s.K₀,s.P₀,s.R₀,s.lt,s.low,s.gen,τ,y,s.j.map w,ty,same ▸ vals _ _ ty,s.ground w,fy⟩

include hi g eg in
private theorem stage_of_born (hw : M.IsOmega w) (od : M.IsOrdinal δ)
    {α K₀ P₀ U₀ : M.Domain} (ad : M.mem α δ) (lo : Levy Z w α K₀ P₀ U₀)
    (h : Generic_d M P₀ U₀ P₀ (fun p => M.mem p P₀ ∧ G p))
    {x : E.Domain} (born : Born Z w P₀ U₀ P U (fun p => M.mem p P₀ ∧ G p) G x) :
    ∃ s : Stage, s.α = α ∧ ∃ y, Fn0_d (s.j.map w) (s.j.map w) y ∧ s.i.map y = x := by
  obtain ⟨p,hp⟩ := h.inhabited
  have O := Levy.poset Z lo
  obtain ⟨j,ck,full,inj⟩ := check_map_l O Z h hp
  have jg z := (gval_check_map_l O Z h hp j ck z (j z)).mpr rfl
  obtain ⟨f,sq,vals⟩ := literal_prefix C lo hi g e eg h ⟨j,inj,full⟩ jg hw
    (od.mem ad) (od.transitive.memberSubset ad) (fun _ => Iff.rfl)
  obtain ⟨τ,y,ν,ty,tx,hν,fy⟩ := born
  let s : Stage := ⟨α,ad,K₀,P₀,U₀,lo,h,⟨j,inj,full⟩,f,jg,sq⟩
  have eq := hν.unique_l O Z h (jg w)
  subst ν
  exact ⟨s,rfl,y,fy,qval_unique_l (vals _ _ ty) tx⟩

include hi g eg in
/-- Being a standard derived real is equivalent to appearing at some
ordinary stage at or above *any given* proper lower bound. -/
theorem standard_after_iff (hw : M.IsOmega w) (od : M.IsOrdinal δ) (s : Stage) (x : E.Domain) :
    StandardRStar Z w δ P U G x ↔
      ∃ t : Stage, M.MemberSubset s.α t.α ∧ ∃ y, Fn0_d (t.j.map w) (t.j.map w) y ∧ t.i.map y = x := by
  constructor
  · rintro ⟨α,K₀,P₀,U₀,ad,lo,h,born⟩
    by_cases le : M.MemberSubset s.α α
    · obtain ⟨t,eq,found⟩ := stage_of_born C hi g eg hw od ad lo h born
      exact ⟨t,eq.symm ▸ le,found⟩
    · have rev : M.MemberSubset α s.α := by
        rcases od.compare_eq_l Z.1 s.lt ad with eq | lt | gt
        · exact (le (fun _ h' => eq ▸ h')).elim
        · exact (le ((od.mem ad).transitive.memberSubset lt)).elim
        · exact (od.mem s.lt).transitive.memberSubset gt
      have up := raise_born C lo s.low (od.mem ad) rev hw s.gen born
      obtain ⟨t,eq,found⟩ := stage_of_born C hi g eg hw od s.lt s.low s.gen up
      exact ⟨t,fun _ h' => eq.symm ▸ h',found⟩
  · rintro ⟨t,_,y,fy,rfl⟩
    exact standard_of_stage C hi g eg hw od t fy

include hi g eg in
/-- The exact intersection, for all endpoint objects (not just reals
presented by the original product). The projection can have a branch
in the full extension a priori; it is reflected to a proper stage. -/
theorem stage_projection_eq_rstar (hw : M.IsOmega w) (od : M.IsOrdinal δ) (s : Stage)
    {Ω Q F : M.Domain} (q : M.IsCartesianProduct I Q w Ω) (words : Fseq_space_d I w Q F)
    {T : s.model.Domain} (tree : Tree_d (s.j.map F) T) (x : E.Domain) :
    StageProjectionUnion s (s.j.map Q) (s.j.map F) T x ↔
      StandardRStar Z w δ P U G x ∧
        Tp_projection_d J (e.map w) (e.map w) (e.map Q) (e.map F) (s.i.map T) x := by
  constructor
  · rintro ⟨t,_,f,names,y,fy,rfl,branch⟩
    exact ⟨standard_of_stage C hi g eg hw od t fy,
      (projection_at_stage hi g s t f names hw q words tree fy).mp branch⟩
  · rintro ⟨real,branch⟩
    obtain ⟨t,le,y,fy,rfl⟩ := (standard_after_iff C hi g eg hw od s x).mp real
    obtain ⟨f,names⟩ := same_names_between s t od hw le
    exact ⟨t,le,f,names,y,fy,rfl,(projection_at_stage hi g s t f names hw q words tree fy).mpr branch⟩

#print axioms standard_of_stage
#print axioms standard_after_iff
#print axioms stage_projection_eq_rstar

end UltimateL.Intro.WeakCollapse.ProductLevy

