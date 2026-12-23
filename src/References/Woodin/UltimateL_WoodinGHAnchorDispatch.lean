import UltimateL_WoodinGHAnchorLayerCode
/-! Extend the very same protected presentation to a surjection onto the
full source layer, without putting any extra predecessors into protected
names. A third, unused tag handles all other values. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private theorem gh_third_tag {w f g : M.Domain} (hw : M.IsOmega w) (idx : Kc_index_d J w f g) :
    ∃ h, Fn0_d w w h ∧ h ≠ f ∧ h ≠ g := by
  obtain ⟨o,_,ow⟩ := hw.1.1
  obtain ⟨i,iw,oi⟩ := idx.fst.2.1 o ow
  obtain ⟨j,jw,oj⟩ := idx.snd.2.1 o ow
  obtain ⟨m,mw,im,jm⟩ := gh_max_nat Z (hw.isOrdinal K) iw jw
  obtain ⟨s,ms,sw⟩ := hw.1.2 m mw
  obtain ⟨h,hf,law⟩ := fn0_constant_l K (A := w) sw
  have hs := (law o s).mpr ⟨ow,rfl⟩
  refine ⟨h,hf,?_,?_⟩
  · rintro rfl
    have eq := (fn0_function_l K hf).1.2 o s i hs oi
    exact KP.mem_irrefl_d K m (im m (eq ▸ ms.predecessor_mem))
  · rintro rfl
    have eq := (fn0_function_l K hf).1.2 o s j hs oj
    exact KP.mem_irrefl_d K m (jm m (eq ▸ ms.predecessor_mem))

set_predicate GhOutsideRead / ghOutsideRead_m (w R f g h S G a v) in M :=
  ⟪v ∉ S ∧ ∃ p ∈ R, GhCodePair(w,f,g,p,h,a) ∧ rd_entry0_sat_l(p,v,G)⟫
set_predicate GhLayerDispatch / ghLayerDispatch_m (w R f g h V S L H G d a v) in M :=
  ⟪(a ∈ L ∧ rd_entry0_sat_l(a,v,H)) ∨ (a ∉ L ∧ GhOutsideRead(w,R,f,g,h,S,G,a,v)) ∨
    (a ∉ L ∧ (¬ ∃ b ∈ V, GhOutsideRead(w,R,f,g,h,S,G,a,b)) ∧ GhEqual(v,d))⟫

set_option maxHeartbeats 950000 in
theorem gh_dispatch_protected_map {w R f g V S L H G d : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (lr : ∀ a, M.mem a L → M.mem a R ∧ GhAnchorBaseLabel (M := M) w R f g a)
    (sv : M.MemberSubset S V) (dv : M.mem d V) (ds : ¬ M.mem d S)
    (hf : M.IsSetFunctionFromTo J H L S) (hs : M.IsSetSurjectiveOnto J H L S)
    (gf : M.IsSetFunctionFromTo J G R V) (gs : M.IsSetSurjectiveOnto J G R V) :
    ∃ F, M.IsSetFunctionFromTo J F R V ∧ M.IsSetSurjectiveOnto J F R V ∧
      (∀ a x, Rd_entry_d a x H → Rd_entry_d a x F) ∧
      (∀ a x, Rd_entry_d a x F → (M.mem a L ↔ M.mem x S)) := by
  obtain ⟨h,oh,nf,ng⟩ := gh_third_tag Z real.1 idx
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have outside {p a} (pr : M.mem p R) (pa : GhCodePair w f g p h a) : ¬ M.mem a L := by
    intro al
    rcases (lr _ al).2 with ⟨q,qr,qa⟩|⟨q,qr,qa⟩
    · exact nf (gh_codePair_inj Z idx (rf _ pr) oh (rf _ qr) idx.fst pa qa).2
    · exact ng (gh_codePair_inj Z idx (rf _ pr) oh (rf _ qr) idx.snd pa qa).2
  have unique {a x y} (ax : GhOutsideRead (M := M) w R f g h S G a x)
      (ay : GhOutsideRead (M := M) w R f g h S G a y) : x = y := by
    obtain ⟨_,p,pr,pa,px⟩ := ax
    obtain ⟨_,q,qr,qa,qy⟩ := ay
    obtain rfl := (gh_codePair_inj Z idx (rf _ pr) oh (rf _ qr) oh pa qa).1
    exact gf.1.2 p x y px qy
  obtainₛ (point) F,ff,read := ⟪a ∈ R ↦ v ∈ V | GhLayerDispatch(w,R,f,g,h,V,S,L,H,G,d,a,v)⟫ using J
  case value =>
    intro a _
    by_cases al : M.mem a L
    · obtain ⟨v,vs,av⟩ := hf.2.2 a al
      refine ⟨v,sv _ vs,.inl ⟨al,av⟩,?_⟩
      rintro y (⟨_,ay⟩|⟨n,_⟩|⟨n,_⟩)
      · exact hf.1.2 a v y av ay
      · exact (n al).elim
      · exact (n al).elim
    by_cases hit : ∃ y, M.mem y V ∧ GhOutsideRead (M := M) w R f g h S G a y
    · obtain ⟨v,vv,av⟩ := hit
      refine ⟨v,vv,.inr (.inl ⟨al,av⟩),?_⟩
      rintro y (⟨n,_⟩|⟨_,ay⟩|⟨_,n,_⟩)
      · exact (al n).elim
      · exact unique av ay
      · exact (n ⟨v,vv,av⟩).elim
    refine ⟨d,dv,.inr (.inr ⟨al,hit,rfl⟩),?_⟩
    rintro y (⟨n,_⟩|⟨_,ax⟩|⟨_,_,eq⟩)
    · exact (al n).elim
    · obtain ⟨_,p,_,_,py⟩ := show GhOutsideRead (M := M) w R f g h S G a y from ax
      exact (hit ⟨y,gf.output_mem_of_pairMember py,ax⟩).elim
    · exact eq.symm
  have up a x (ax : Rd_entry_d a x H) : Rd_entry_d a x F :=
    (read a x).mpr ⟨(lr a (hf.input_mem_of_pairMember ax)).1,.inl ⟨hf.input_mem_of_pairMember ax,ax⟩⟩
  refine ⟨F,ff,?_,up,?_⟩
  · intro v vv
    by_cases vs : M.mem v S
    · obtain ⟨a,al,av⟩ := hs v vs
      exact ⟨a,(lr _ al).1,up a v av⟩
    obtain ⟨p,pr,pv⟩ := gs v vv
    obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx (rf p pr) oh
    have ar := (real.2 a).mpr (fn0_function_l K pa.1)
    exact ⟨a,ar,(read a v).mpr ⟨ar,.inr (.inl ⟨outside pr pa,vs,p,pr,pa,pv⟩)⟩⟩
  · intro a x ax
    rcases ((read a x).mp ax).2 with ⟨al,hx⟩|⟨al,hx⟩|⟨al,_,rfl⟩
    · exact ⟨fun _ => hf.output_mem_of_pairMember hx,fun _ => al⟩
    · exact iff_of_false al hx.1
    · exact iff_of_false al ds

#print axioms gh_dispatch_protected_map
end UltimateL.Intro.RankMarker
