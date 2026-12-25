import UltimateL_WoodinGHSlidingTag
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R W η F G H P O L' x y p u r q c l : M.Domain}

variable {f g : M.Domain}
variable {I α ζ V θ ν ξ τ δ : M.Domain}
variable {o v : M.Domain}


variable {p' r' n' Y' : M.Domain}
variable (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (zw : M.mem z w) (ow : M.mem o w) (ew : M.mem e w)
    (zo : z ≠ o) (ze : z ≠ e) (oe : o ≠ e)
    (rr : M.mem r R) (rs : M.mem r' R)
    (pow : GhSlidingPower (M:=M) R U P)

variable (one : GhWideReads (M:=M) w f g R z o e D P G p r Y B)
    (two : GhWideReads (M:=M) w f g R z o e D P G p' r' Y' B)

include Z real idx zw zo ze rr rs one two in
theorem gh_wide_read_header : r=r' := by
  obtain ⟨c,cr,t⟩ := gh_wide_tag_exists Z real idx zw zw zw rr
  rcases (two c cr).mp ((one c cr).mpr (.inl t)) with tag|block|cell
  · exact (gh_wide_tag_unique Z real idx rr rs t tag).2.2
  · obtain ⟨_,_,_,_,_,_,a,ar,_,_,_,tag⟩ := block
    exact (zo (gh_wide_tag_unique Z real idx rr ar t tag).1).elim
  obtain ⟨_,_,_,_,a,ar,_,_,tag⟩ := cell
  exact (ze (gh_wide_tag_unique Z real idx rr ar t tag).1).elim

include Z real idx zw ow zo oe rs one two in
theorem gh_wide_read_block (iw : M.mem i w) (dh : M.mem d D) (kw : M.mem k w)
    (idp : Rd_entry_d i d p) (dk : Rd_entry_d d k G) :
    ∃ h, M.mem h D ∧ Rd_entry_d i h p' ∧ Rd_entry_d h k G := by
  obtain ⟨v,vf,read⟩ := ZF.exists_constantFunction Z J (source:=w) kw
  have vr := (real.2 v).mpr vf
  have zk := (read z k).mpr ⟨zw,rfl⟩
  obtain ⟨c,cr,t⟩ := gh_wide_tag_exists Z real idx zw ow iw vr
  have cb := (one c cr).mpr (.inr (.inl ⟨i,iw,d,dh,k,kw,v,vr,idp,dk,zk,t⟩))
  rcases (two c cr).mp cb with tag|block|cell
  · exact (zo (gh_wide_tag_unique Z real idx vr rs t tag).1.symm).elim
  · obtain ⟨j,_,h,hd,l,_,a,ar,jh,hl,zl,tag⟩ := block
    obtain ⟨_,rfl,rfl⟩ := gh_wide_tag_unique Z real idx vr ar t tag
    obtain rfl := vf.1.2 z _ _ zk zl
    exact ⟨h,hd,jh,hl⟩
  obtain ⟨_,_,_,_,a,ar,_,_,tag⟩ := cell
  exact (oe (gh_wide_tag_unique Z real idx vr ar t tag).1).elim

include Z real idx zw ew ze oe rs pow one two in
theorem gh_wide_read_set (iw : M.mem i w) (hp : M.mem H P)
    (ih : Rd_entry_d i H Y) (ih' : Rd_entry_d i Q Y')
    (yf' : M.IsSetFunctionFromTo J Y' n' P) : M.MemberSubset H Q := by
  intro v vh
  have vr := ((pow H).mp hp).2 v vh
  obtain ⟨c,cr,t⟩ := gh_wide_tag_exists Z real idx zw ew iw vr
  have cb := (one c cr).mpr (.inr (.inr ⟨i,iw,H,hp,v,vr,ih,vh,t⟩))
  rcases (two c cr).mp cb with tag|block|cell
  · exact (ze (gh_wide_tag_unique Z real idx vr rs t tag).1.symm).elim
  · obtain ⟨_,_,_,_,_,_,a,ar,_,_,_,tag⟩ := block
    exact (oe (gh_wide_tag_unique Z real idx vr ar t tag).1.symm).elim
  obtain ⟨j,_,h,_,a,ar,jh,ah,tag⟩ := cell
  obtain ⟨_,rfl,rfl⟩ := gh_wide_tag_unique Z real idx vr ar t tag
  exact yf'.1.2 i h Q jh ih' ▸ ah

#print axioms gh_wide_read_header
#print axioms gh_wide_read_block
#print axioms gh_wide_read_set
end UltimateL.Intro.RankMarker
