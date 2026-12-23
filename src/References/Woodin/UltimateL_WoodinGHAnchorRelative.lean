import UltimateL_WoodinGHAnchorDispatch
/-! The protected, genuinely presented subgraph can be chosen inside
ANY transitive source layer containing all reals. The set of all reals
is not a value in this subgraph and remains available as a default. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1950000 in
theorem gh_presented_real_base_in_layer_spec {w R θ f g V : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    (vt : M.TransitiveSet V) (rv : M.MemberSubset R V) :
    ∃ A L P S H, GhPresented Z w R θ A ∧ M.MemberSubset A R ∧
      (∀ c, M.mem c A → ∃ a, M.mem a R ∧ ∃ b, M.mem b R ∧ GhCodePair w f g a b c) ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c A) ∧
      (∀ b, M.mem b L → M.mem b R ∧ GhAnchorBaseLabel (M := M) w R f g b) ∧
      (∀ a b, Rd_entry_d a b P → M.mem a L ∧ M.mem b L) ∧
      M.MemberSubset R S ∧ M.MemberSubset S V ∧ ¬ M.mem R S ∧ Wc_map_d L P S H ∧
      (∀ a b x y, Rd_entry_d a x H → Rd_entry_d b y H → (Rd_entry_d a b P ↔ M.mem x y)) ∧
      (∀ x b, M.mem x R → GhCodePair w f g x f b → Rd_entry_d b x H) ∧
      ∃ C t, GhLabels (M := M) w C t ∧ ∀ (A : M.Domain), M.MemberSubset A V → ∀ a,
        (GhAnchorInside (M := M) w R f g t A a ↔ ∃ x, M.mem x A ∧ Rd_entry_d a x H) := by
  obtain ⟨B,D,Q,T,F,pr,sub,_,read,dr,ends,all,wf,edge,mark,noR,C,t,lab,tag⟩ :=
    gh_presented_protected_real_base_spec Z real ad dc th idx
  obtain ⟨A,hA,ab,coded,hit⟩ := gh_restrict_presented_anchor Z real ad dc th idx lab rv pr
  obtain ⟨P,_,decode⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := A)
  obtainₛ S,ss := ⟪y ∈ T | y ∈ V⟫
  obtainₛ L,ls := ⟪a ∈ D | ∃ v ∈ V, rd_entry0_sat_l(a,v,F)⟫
  have ff := fn0_function_l K wf.function
  have al {a} (inL : M.mem a L) := (dr a).mp ((ls a).mp inL).1
  have tagOf {a} (aD : M.mem a D) : ∃ i : Bool, ∃ p, M.mem p R ∧
      GhCodePair w f g p (ghAnchorTag (M := M) f g i) a := by
    rcases ((dr a).mp aD).2 with ⟨p,pr,pa⟩|⟨p,pr,pa⟩
    · exact ⟨false,p,pr,pa⟩
    · exact ⟨true,p,pr,pa⟩
  have inside {a v} (av : Rd_entry_d a v F) : GhAnchorInside (M := M) w R f g t V a ↔ M.mem v V := by
    constructor
    · rintro ⟨i,p,pr,pa,inV⟩
      exact (ff.1.2 a _ v (tag i p a pr pa) av) ▸ inV
    · intro vv
      obtain ⟨i,p,pr,pa⟩ := tagOf (ff.input_mem_of_pairMember av)
      exact ⟨i,p,pr,pa,(ff.1.2 a v _ av (tag i p a pr pa)) ▸ vv⟩
  have lower {a b} (p : Rd_entry_d a b P) : Rd_entry_d a b Q := by
    obtain ⟨ar,br,c,pair,ca⟩ := (decode a b).mp p
    exact (read a b).mpr ⟨ar,br,c,pair,ab c ca⟩
  have lift {a b v} (bv : Rd_entry_d b v F) (vv : M.mem v V) (q : Rd_entry_d a b Q) :
      Rd_entry_d a b P := by
    obtain ⟨ar,br,c,pair,cb⟩ := (read a b).mp q
    exact (decode a b).mpr ⟨ar,br,c,pair,(hit a b c ar br pair).mpr ⟨cb,(inside bv).mpr vv⟩⟩
  have endpts a b (p : Rd_entry_d a b P) : M.mem a L ∧ M.mem b L := by
    have q := lower p
    obtain ⟨ar,br,c,pair,ca⟩ := (decode a b).mp p
    obtain ⟨ad',bd⟩ := ends a b q
    obtain ⟨x,_,ax⟩ := ff.2.2 a ad'
    obtain ⟨y,_,by'⟩ := ff.2.2 b bd
    have yv := (inside by').mp ((hit a b c ar br pair).mp ca).2
    exact ⟨(ls a).mpr ⟨ad',x,vt y yv x ((edge a b x y ax by').mp q),ax⟩,
      (ls b).mpr ⟨bd,y,yv,by'⟩⟩
  obtainₛ (point) H,hh,look := ⟪a ∈ L ↦ v ∈ S | rd_entry0_sat_l(a,v,F)⟫ using J
  case value =>
    intro a inL
    obtain ⟨_,v,vv,av⟩ := (ls a).mp inL
    exact ⟨v,(ss v).mpr ⟨ff.output_mem_of_pairMember av,vv⟩,av,fun u au => ff.1.2 a v u av au⟩
  have sur : M.IsSetSurjectiveOnto J H L S := by
    intro v vs
    obtain ⟨vt',vv⟩ := (ss v).mp vs
    obtain ⟨a,ad',av⟩ := wf.onto v vt'
    have inL := (ls a).mpr ⟨ad',v,vv,av⟩
    exact ⟨a,inL,(look a v).mpr ⟨inL,av⟩⟩
  have exactEdge a b x y (ax : Rd_entry_d a x H) (by' : Rd_entry_d b y H) :
      Rd_entry_d a b P ↔ M.mem x y := by
    have av := ((look a x).mp ax).2
    have bv := ((look b y).mp by').2
    exact ⟨fun p => (edge a b x y av bv).mp (lower p),fun xy =>
      lift bv ((ss y).mp (hh.output_mem_of_pairMember by')).2 ((edge a b x y av bv).mpr xy)⟩
  refine ⟨A,L,P,S,H,hA,fun c ca => sub c (ab c ca),coded,decode,fun b inL => al inL,endpts,
    fun x xr => (ss x).mpr ⟨all x xr,rv x xr⟩,fun x xs => ((ss x).mp xs).2,
    fun rs => noR ((ss R).mp rs).1,⟨?_,fn0_of_function_l K hh,sur,?_⟩,exactEdge,?_,C,t,lab,?_⟩
  · intro x xs y yx
    obtain ⟨xt,xv⟩ := (ss x).mp xs
    exact (ss y).mpr ⟨wf.transitive x xt y yx,vt x xv y yx⟩
  · intro a _ y _ ay x xs
    constructor
    · intro xy
      obtain ⟨b,bl,bx⟩ := sur x xs
      exact ⟨b,bl,(exactEdge b a x y bx ay).mpr xy,bx⟩
    · rintro ⟨b,_,ba,bx⟩
      exact (exactEdge b a x y bx ay).mp ba
  · intro x b xr xb
    have bx := mark x b xr xb
    exact (look b x).mpr ⟨(ls b).mpr ⟨ff.input_mem_of_pairMember bx,x,rv x xr,bx⟩,bx⟩

  · intro A ar a
    constructor
    · rintro ⟨i,p,pr,pa,hit⟩
      have ax := tag i p a pr pa
      have xv := ar _ hit
      exact ⟨_,hit,(look _ _).mpr ⟨(ls _).mpr ⟨ff.input_mem_of_pairMember ax,_,xv,ax⟩,ax⟩⟩
    · rintro ⟨x,xa,ax⟩
      obtain ⟨al,af⟩ := (look a x).mp ax
      obtain ⟨i,p,pr,pa⟩ := tagOf ((ls a).mp al).1
      exact ⟨i,p,pr,pa,(ff.1.2 a x _ af (tag i p a pr pa)) ▸ xa⟩


theorem gh_presented_real_base_in_layer {w R θ f g V : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    (vt : M.TransitiveSet V) (rv : M.MemberSubset R V) :
    ∃ A L P S H, GhPresented Z w R θ A ∧ M.MemberSubset A R ∧
      (∀ c, M.mem c A → ∃ a, M.mem a R ∧ ∃ b, M.mem b R ∧ GhCodePair w f g a b c) ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c A) ∧
      (∀ b, M.mem b L → M.mem b R ∧ GhAnchorBaseLabel (M := M) w R f g b) ∧
      (∀ a b, Rd_entry_d a b P → M.mem a L ∧ M.mem b L) ∧
      M.MemberSubset R S ∧ M.MemberSubset S V ∧ ¬ M.mem R S ∧ Wc_map_d L P S H ∧
      (∀ a b x y, Rd_entry_d a x H → Rd_entry_d b y H → (Rd_entry_d a b P ↔ M.mem x y)) ∧
      (∀ x b, M.mem x R → GhCodePair w f g x f b → Rd_entry_d b x H) := by
  obtain ⟨A,L,P,S,H,pres,ar,code,read,lr,ends,all,sv,notR,wf,edge,mark,_⟩ :=
    gh_presented_real_base_in_layer_spec Z real ad dc th idx vt rv
  exact ⟨A,L,P,S,H,pres,ar,code,read,lr,ends,all,sv,notR,wf,edge,mark⟩

#print axioms gh_presented_real_base_in_layer_spec
#print axioms gh_presented_real_base_in_layer
end UltimateL.Intro.RankMarker
