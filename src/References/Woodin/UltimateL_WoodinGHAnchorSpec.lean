import UltimateL_WoodinGHAnchorPresentation
/-! Expose the exact lookup on names in the common protected graph, tying
its discrete pointclass test to the same internal enumeration. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R f g : M.Domain}
set_option maxHeartbeats 900000 in
theorem gh_anchor_base_map_spec {C E o : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ow : M.mem o w) (range : GhDigitRange (M := M) w C)
    (ef : Fn0_d w C E) (surj : ∀ y, M.mem y C → ∃ i, M.mem i w ∧ Rd_entry_d i y E) :
    ∃ T F, (∀ b y, M.mem b R → (Rd_entry_d b y F ↔ GhAnchorBaseValue (M := M) w R f g o E b y)) ∧
      M.TransitiveSet T ∧ M.MemberSubset R T ∧
      M.IsSetFunctionFromTo J F R T ∧
      (∀ y, M.mem y T → ∃ b, M.mem b R ∧ GhAnchorBaseLabel (M := M) w R f g b ∧ Rd_entry_d b y F) ∧
      (∀ x b, M.mem x R → GhCodePair w f g x f b → Rd_entry_d b x F) := by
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
  refine ⟨T,F,fun b y br => (read b y).trans (and_iff_right br),tr,fun x xr => (un x).mpr (.inl xr),fn,?_,anchors⟩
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


variable (real : Baire_d J w R)
include real in
theorem gh_anchor_labels_spec {o C E : M.Domain} (ow : M.mem o w) (range : GhDigitRange (M := M) w C)
    (oe : Od_d E) (ef : Fn0_d w C E) (surj : ∀ y, M.mem y C → ∃ i, M.mem i w ∧ Rd_entry_d i y E) :
    ∃ t, (∀ x, Fn0_d w w x → GhLookup (M := M) o E x (t x)) ∧ GhLabels (M := M) w C t := by
  obtain ⟨n,s,nw⟩ := real.1.1.2 o ow
  have uniq x (xf : Fn0_d w w x) a b (h : GhLookup (M := M) o E x a)
      (k : GhLookup (M := M) o E x b) : a = b := by
    obtain ⟨i,oi,ia⟩ := h
    obtain ⟨j,oj,jb⟩ := k
    obtain rfl := (fn0_function_l K xf).1.2 _ _ _ oi oj
    exact (fn0_function_l K ef).1.2 _ _ _ ia jb
  let φ : BinarySchema 2 := ⟨closedₛ ghLookup_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [o,E].get i,fun _ => w⟩
  obtain ⟨f,read,law⟩ := gh_reading_make Z real φ ρ
    (Fin.cases (od_ordinal_l Z ((real.1.isOrdinal K).mem ow)) (Fin.cases oe (fun i => i.elim0)))
    (S := GhLookup (M := M) o E) (by
      intro x a
      simp only [φ,schema_eval,ghLookup_sat_l Z.1]
      rfl) (by
        intro x xf
        obtain ⟨i,iw,oi⟩ := xf.2.1 o ow
        obtain ⟨a,_,ia⟩ := ef.2.1 i iw
        exact ⟨a,⟨i,oi,ia⟩,fun b => uniq x xf a b ⟨i,oi,ia⟩⟩)
  have disc : GhDiscrete (M := M) w f := by
    intro x xf
    obtain ⟨i,oi,ia⟩ := law x xf
    exact ⟨n,nw,fun y yf near => uniq y yf _ _ ⟨i,(near o s.predecessor_mem i).mp oi,ia⟩ (law y yf)⟩
  refine ⟨f,law,⟨read,?_,?_⟩,disc,?_⟩
  · intro x xf a
    obtain ⟨m,mw,h⟩ := disc x xf
    exact ⟨m,mw,fun y yf p => by rw [h y yf p]⟩
  · intro x xf
    obtain ⟨_,_,ia⟩ := law x xf
    exact range.1 _ (ef.bound_l ia).2
  · intro a ac
    obtain ⟨i,iw,ia⟩ := surj a ac
    obtain ⟨x,xf,h⟩ := ZF.exists_constantFunction Z J (source := w) iw
    have fx := fn0_of_function_l K xf
    exact ⟨x,fx,uniq x fx _ _ (law x fx) ⟨i,(h o i).mpr ⟨ow,rfl⟩,ia⟩⟩


#print axioms gh_anchor_base_map_spec
#print axioms gh_anchor_labels_spec
end UltimateL.Intro.RankMarker
