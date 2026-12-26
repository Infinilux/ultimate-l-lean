import UltimateL_WoodinGHDigitRange
import UltimateL_WoodinGHNamedFormula
import UltimateL_WoodinGHGraphTest
import UltimateL_WoodinGHMarkedMap

/-! The common part of the graph can name all reals without any choice
over the reals. Use two disjoint literal tags: the f-tag of x names x,
and the g-tag of r names the r(0)-th member of the fixed countable
transitive digit range. Thus all proper members of every real already
have digit-range names, and no Jensen witness is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R f g : M.Domain}

set_predicate GhAnchorBaseLabel / ghAnchorBaseLabel_m (w R f g b) in M :=
  ⟪(∃ x ∈ R, GhCodePair(w,f,g,x,f,b)) ∨ (∃ x ∈ R, GhCodePair(w,f,g,x,g,b))⟫

set_predicate GhAnchorBaseValue / ghAnchorBaseValue_m (w R f g o E b y) in M using Z.1 :=
  ⟪(∃ x ∈ R, GhCodePair(w,f,g,x,f,b) ∧ GhEqual(y,x)) ∨
    (∃ r ∈ R, ∃ i ∈ w, GhCodePair(w,f,g,r,g,b) ∧ rd_entry0_sat_l(o,i,r) ∧ rd_entry0_sat_l(i,y,E)) ∨
    ((¬∃ x ∈ R, GhCodePair(w,f,g,x,f,b)) ∧ (¬∃ r ∈ R, GhCodePair(w,f,g,r,g,b)) ∧ rd_entry0_sat_l(o,y,E))⟫

set_option maxHeartbeats 900000 in
theorem gh_anchor_base_map (real : Baire_d J w R) (idx : Kc_index_d J w f g) :
    ∃ T F, M.TransitiveSet T ∧ M.MemberSubset R T ∧
      M.IsSetFunctionFromTo J F R T ∧
      (∀ y, M.mem y T → ∃ b, M.mem b R ∧ GhAnchorBaseLabel (M := M) w R f g b ∧ Rd_entry_d b y F) ∧
      (∀ x b, M.mem x R → GhCodePair w f g x f b → Rd_entry_d b x F) := by
  obtain ⟨C,E,range,_,ef,surj⟩ := gh_digit_range Z real.1
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtainₛ T,un := ⟪R ∪ C⟫
  have tr : M.TransitiveSet T := by
    intro x xt p px
    rcases (un x).mp xt with hx|hx
    · exact (un p).mpr (.inr (range.2 x (fn0_of_function_l K ((real.2 x).mp hx)) p px))
    · exact (un p).mpr (.inr (range.1 x hx p px))
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have ne := gh_index_distinct Z real.1 idx
  have gm := fn0_function_l K ef
  obtainₛ (point) F,fn,read := ⟪b ∈ R ↦ y ∈ T | GhAnchorBaseValue(w,R,f,g,o,E,b,y)⟫ using J
  case value =>
    intro b _
    by_cases h : ∃ x, M.mem x R ∧ GhCodePair w f g x f b
    · obtain ⟨x,xr,pair⟩ := h
      refine ⟨x,(un x).mpr (.inl xr),.inl ⟨x,xr,pair,rfl⟩,?_⟩
      rintro y (⟨x',xr',p',rfl⟩|⟨z,zr,_,_,p',_⟩|⟨no,_⟩)
      · exact (gh_codePair_inj Z idx (rf x xr) idx.fst (rf _ xr') idx.fst pair p').1
      · exact (ne (gh_codePair_inj Z idx (rf x xr) idx.fst (rf z zr) idx.snd pair p').2).elim
      · exact (no ⟨x,xr,pair⟩).elim
    by_cases k : ∃ r, M.mem r R ∧ GhCodePair w f g r g b
    · obtain ⟨r,rr,pair⟩ := k
      obtain ⟨i,iw,oi⟩ := (rf r rr).2.1 o ow
      obtain ⟨y,yc,iy⟩ := ef.2.1 i iw
      refine ⟨y,(un y).mpr (.inr yc),.inr (.inl ⟨r,rr,i,iw,pair,oi,iy⟩),?_⟩
      rintro z (⟨x,xr,p',_⟩|⟨s,sr,j,_,p',oj,jz⟩|⟨_,no,_⟩)
      · exact (h ⟨x,xr,p'⟩).elim
      · obtain rfl := (gh_codePair_inj Z idx (rf r rr) idx.snd (rf s sr) idx.snd pair p').1
        obtain rfl := ((real.2 r).mp rr).1.2 o i j oi oj
        exact gm.1.2 i y z iy jz
      · exact (no ⟨r,rr,pair⟩).elim
    obtain ⟨y,yc,oy⟩ := ef.2.1 o ow
    refine ⟨y,(un y).mpr (.inr yc),.inr (.inr ⟨h,k,oy⟩),?_⟩
    rintro z (⟨x,xr,p',_⟩|⟨s,sr,_,_,p',_⟩|⟨_,_,oz⟩)
    · exact (h ⟨x,xr,p'⟩).elim
    · exact (k ⟨s,sr,p'⟩).elim
    · exact gm.1.2 o y z oy oz
  have anchors x b (xr : M.mem x R) (xb : GhCodePair w f g x f b) : Rd_entry_d b x F :=
    (read b x).mpr ⟨(real.2 b).mpr (fn0_function_l K xb.1),.inl ⟨x,xr,xb,rfl⟩⟩
  refine ⟨T,F,tr,fun x xr => (un x).mpr (.inl xr),fn,?_,anchors⟩
  intro y yt
  rcases (un y).mp yt with yr|yc
  · obtain ⟨b,xb⟩ := gh_codePair_exists Z real.1 idx (rf y yr) idx.fst
    exact ⟨b,(real.2 b).mpr (fn0_function_l K xb.1),Or.inl ⟨y,yr,xb⟩,anchors y b yr xb⟩
  obtain ⟨i,iw,iy⟩ := surj y yc
  obtain ⟨r,rfn,rr⟩ := ZF.exists_constantFunction Z J (source := w) iw
  obtain ⟨b,pair⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K rfn) idx.snd
  have br := (real.2 b).mpr (fn0_function_l K pair.1)
  exact ⟨b,br,Or.inr ⟨r,(real.2 r).mpr rfn,pair⟩,(read b y).mpr ⟨br,.inr (.inl ⟨r,(real.2 r).mpr rfn,i,iw,pair,
    (rr o i).mpr ⟨ow,rfl⟩,iy⟩)⟩⟩

#print axioms gh_anchor_base_map
end UltimateL.Intro.RankMarker
