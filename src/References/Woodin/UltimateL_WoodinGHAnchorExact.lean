import UltimateL_WoodinGHAnchorCode
import UltimateL_WoodinGHNoRealList
/-! A common protected graph on the two native families of marked names:
the *actual* encoded edge set is homogeneously presented and its named
collapse already covers every real. No source graph or offered union
is used for its construction. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1950000 in
theorem gh_presented_protected_real_base_spec {w R θ f g : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g) :
    ∃ B L P T F, GhPresented Z w R θ B ∧ M.MemberSubset B R ∧
      (∀ c, M.mem c B → ∃ a, M.mem a R ∧ ∃ b, M.mem b R ∧ GhCodePair w f g a b c) ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c B) ∧
      (∀ b, M.mem b L ↔ M.mem b R ∧ GhAnchorBaseLabel (M := M) w R f g b) ∧
      (∀ a b, Rd_entry_d a b P → M.mem a L ∧ M.mem b L) ∧
      M.MemberSubset R T ∧ Wc_map_d L P T F ∧
      (∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem x y)) ∧
      (∀ x b, M.mem x R → GhCodePair w f g x f b → Rd_entry_d b x F) ∧
      ¬ M.mem R T ∧ ∃ C t, GhLabels (M := M) w C t ∧
        ∀ (i : Bool) p a, M.mem p R → GhCodePair w f g p (ghAnchorTag (M := M) f g i) a →
          Rd_entry_d a (ghAnchorVal (M := M) t i p) F := by
  obtain ⟨C,E,range,oe,ef,surj⟩ := gh_digit_range Z real.1
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨t,tlaw,labels⟩ := gh_anchor_labels_spec Z real ow range oe ef surj
  obtain ⟨T,G,val,tr,all,fn,onto,anchors⟩ := gh_anchor_base_map_spec Z real idx ow range ef surj
  obtain ⟨B,pres,sub,coded,hit⟩ := gh_anchor_code_presented Z real ad dc th idx range labels
  obtain ⟨P,_,read⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := B)
  obtainₛ L,lr := ⟪a ∈ R | GhAnchorBaseLabel(w,R,f,g,a)⟫
  have rf p (pr : M.mem p R) := fn0_of_function_l K ((real.2 p).mp pr)
  have tagR {p a} {i : Bool} (pr : M.mem p R)
      (pa : GhCodePair w f g p (ghAnchorTag (M := M) f g i) a) : M.mem a L := by
    refine (lr a).mpr ⟨(real.2 a).mpr (fn0_function_l K pa.1),?_⟩
    cases i with
    | false => exact Or.inl ⟨p,pr,pa⟩
    | true => exact Or.inr ⟨p,pr,pa⟩
  have tagV {p a} {i : Bool} (pr : M.mem p R)
      (pa : GhCodePair w f g p (ghAnchorTag (M := M) f g i) a) :
      Rd_entry_d a (ghAnchorVal (M := M) t i p) G := by
    cases i with
    | false => exact anchors p a pr pa
    | true =>
      obtain ⟨j,oj,jt⟩ := tlaw p (rf p pr)
      exact (val a (t p) ((real.2 a).mpr (fn0_function_l K pa.1))).mpr
        (Or.inr (Or.inl ⟨p,pr,j,((rf p pr).bound_l oj).2,pa,oj,jt⟩))
  have tagL {a} (al : M.mem a L) : ∃ i : Bool, ∃ p, M.mem p R ∧
      GhCodePair w f g p (ghAnchorTag (M := M) f g i) a := by
    rcases ((lr a).mp al).2 with ⟨p,pr,pa⟩|⟨p,pr,pa⟩
    · exact ⟨false,p,pr,pa⟩
    · exact ⟨true,p,pr,pa⟩
  have arc {a b} (ar : M.mem a R) (br : M.mem b R) :
      Rd_entry_d a b P ↔ GhTaggedAtom (M := M) w R f g t a b := by
    refine ⟨?_,?_⟩
    · intro ab
      obtain ⟨_,_,c,p,cb⟩ := (read a b).mp ab
      exact (hit a b c ar br p).mp cb
    · intro h
      obtain ⟨c,p⟩ := gh_codePair_exists Z real.1 idx (rf a ar) (rf b br)
      exact (read a b).mpr ⟨ar,br,c,p,(hit a b c ar br p).mpr h⟩
  have endpoints a b (ab : Rd_entry_d a b P) : M.mem a L ∧ M.mem b L := by
    obtain ⟨ar,br,_⟩ := (read a b).mp ab
    obtain ⟨i,j,p,pr,q,qr,pa,qb,_⟩ := (arc ar br).mp ab
    exact ⟨tagR pr pa,tagR qr qb⟩
  obtainₛ (point) F,ff,look := ⟪b ∈ L ↦ y ∈ T | rd_entry0_sat_l(b,y,G)⟫ using J
  case value =>
    intro a al
    obtain ⟨p,pt,ap⟩ := fn.2.2 a ((lr a).mp al).1
    exact ⟨p,pt,ap,fun u h => fn.1.2 a p u ap h⟩
  have fs : M.IsSetSurjectiveOnto J F L T := by
    intro p pt
    obtain ⟨a,ar,inL,ap⟩ := onto p pt
    have al := (lr a).mpr ⟨ar,inL⟩
    exact ⟨a,al,(look a p).mpr ⟨al,ap⟩⟩
  have exactArc a b x y (ax : Rd_entry_d a x F) (by' : Rd_entry_d b y F) :
      Rd_entry_d a b P ↔ M.mem x y := by
    obtain ⟨al,ax'⟩ := (look a x).mp ax
    obtain ⟨bl,by''⟩ := (look b y).mp by'
    rw [arc ((lr a).mp al).1 ((lr b).mp bl).1]
    constructor
    · rintro ⟨i,j,p,pr,q,qr,pa,qb,h⟩
      exact (fn.1.2 a _ x (tagV pr pa) ax') ▸ (fn.1.2 b _ y (tagV qr qb) by'') ▸ h
    · intro h
      obtain ⟨i,p,pr,pa⟩ := tagL al
      obtain ⟨j,q,qr,qb⟩ := tagL bl
      exact ⟨i,j,p,pr,q,qr,pa,qb,(fn.1.2 a x _ ax' (tagV pr pa)) ▸
        (fn.1.2 b y _ by'' (tagV qr qb)) ▸ h⟩
  refine ⟨B,L,P,T,F,pres,sub,coded,read,lr,endpoints,all,⟨tr,fn0_of_function_l K ff,fs,?_⟩,exactArc,?_,?_,C,t,labels,?_⟩
  · intro a _ y _ ay x xt
    constructor
    · intro xy
      obtain ⟨b,bl,bx⟩ := fs x xt
      exact ⟨b,bl,(exactArc b a x y bx ay).mpr xy,bx⟩
    · rintro ⟨b,_,ba,bx⟩
      exact (exactArc b a x y bx ay).mp ba
  · intro x b xr xb
    exact (look b x).mpr ⟨tagR (i := false) xr xb,anchors x b xr xb⟩

  · intro rt
    obtain ⟨a,al,ar⟩ := fs R rt
    obtain ⟨i,p,pr,pa⟩ := tagL al
    have eq := fn.1.2 a R _ ((look a R).mp ar).2 (tagV pr pa)
    cases i with
    | false =>
      change R = p at eq
      exact KP.mem_irrefl_d K R (eq ▸ pr)
    | true =>
      change R = t p at eq
      obtain ⟨j,_,jp⟩ := tlaw p (rf p pr)
      have rc : M.mem R C := eq.symm ▸ (ef.bound_l jp).2
      obtain ⟨x,xr,missing⟩ := gh_no_real_list Z real ad dc (real.1.isOrdinal K) (F := E)
        (fun i x y => (fn0_function_l K ef).1.2 i x y)
      exact missing (surj x (range.1 R rc x xr))
  · intro i p a pr pa
    exact (look a _).mpr ⟨tagR pr pa,tagV pr pa⟩

set_option maxHeartbeats 1950000 in
theorem gh_presented_protected_real_base {w R θ f g : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g) :
    ∃ B L P T F, GhPresented Z w R θ B ∧ M.MemberSubset B R ∧
      (∀ c, M.mem c B → ∃ a, M.mem a R ∧ ∃ b, M.mem b R ∧ GhCodePair w f g a b c) ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c B) ∧
      (∀ b, M.mem b L ↔ M.mem b R ∧ GhAnchorBaseLabel (M := M) w R f g b) ∧
      (∀ a b, Rd_entry_d a b P → M.mem a L ∧ M.mem b L) ∧
      M.MemberSubset R T ∧ Wc_map_d L P T F ∧
      (∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem x y)) ∧
      (∀ x b, M.mem x R → GhCodePair w f g x f b → Rd_entry_d b x F) := by
  obtain ⟨B,L,P,T,F,pres,sub,code,read,lr,ends,all,wf,edge,anchors,_⟩ :=
    gh_presented_protected_real_base_spec Z real ad dc th idx
  exact ⟨B,L,P,T,F,pres,sub,code,read,lr,ends,all,wf,edge,anchors⟩

#print axioms gh_presented_protected_real_base_spec
#print axioms gh_presented_protected_real_base
end UltimateL.Intro.RankMarker
