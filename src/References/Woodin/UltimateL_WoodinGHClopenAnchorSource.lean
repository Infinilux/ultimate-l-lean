import UltimateL_WoodinGHClopenProtectedNames
import UltimateL_WoodinGHAnchorRelative
import UltimateL_WoodinGHVoteDirectedRoot

/-! Construct a genuine clopen-labelled Jensen source graph while keeping
the exact already-presented all-real backbone predecessor-closed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

structure GhAnchoredClopenJensenSource (w R θ f g A S x : M.Domain) : Prop where
  sourceSeed : M.MemberSubset A R ∧ Seed (M := M) A R S
  existsFrame : ∃ β γ T V H C B L P U F E Q,
    M.mem β γ ∧ M.mem γ θ ∧ M.IsLimitOrdinal β ∧
    Ja_d (M := M) S β T ∧ Ja_d (M := M) S γ V ∧
    M.TransitiveSet T ∧ M.MemberSubset T V ∧
    (∃ st : M.mem S T, GhReadyAt (M := M) S T st) ∧
    GhNativeRootDecoder (M := M) T x decode ∧
    GhProtectedClopenLayerNames Z w R f g T V H C L F U ∧
    GhPresented Z w R θ B ∧ M.MemberSubset B E ∧ M.MemberSubset E R ∧
    M.MemberSubset L R ∧ M.MemberSubset R U ∧ Wc_map_d L P U F ∧
    (∀ a b, M.mem a L → M.mem b L → (Rd_entry_d a b P ↔ Rd_entry_d a b Q)) ∧
    (∀ a b, M.mem a R → M.mem b L → Rd_entry_d a b Q → M.mem a L) ∧
    Wc_map_d R Q V H ∧
    (∀ a b u v, Rd_entry_d a u H → Rd_entry_d b v H → (Rd_entry_d a b Q ↔ M.mem u v)) ∧
    (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
    (∀ Y, M.MemberSubset B Y → M.MemberSubset Y E → ∃ Q', 
      (∀ a b, Rd_entry_d a b Q' ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
      (∀ y, M.mem y R → ∃ a, M.mem a L ∧ GhRealRow Z w R Q' a y))

set_option maxHeartbeats 2700000 in
theorem gh_anchored_clopen_jensen_source {w R θ f g A S x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x) :
    GhAnchoredClopenJensenSource Z w R θ f g A S x := by
  let K := ZF.models_kpi_l Z
  obtain ⟨β,γ,T,V,_,_,βγ,γθ,lim,lev,vlev,trT,trV,tv,⟨st,ready⟩,point,_⟩ :=
    gh_actual_clopen_jensen_names Z real idx th ar seed all xr od
  have rt' : M.mem R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact trT S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  have rt := trT R rt'
  obtain ⟨B,L,P,U,F,bp,br,bc,pread,labels,ends,ru,ut,notRu,bwf,be,lit⟩ :=
    gh_presented_real_base_in_layer Z real ad dc th idx trT rt
  have βθ := th.1.transitive γ γθ β βγ
  obtain ⟨J₁,jf,jo⟩ := ja_below_theta_surjected_by_reals Z real th βθ ar seed lev
  obtain ⟨J₂,kf,ko⟩ := ja_below_theta_surjected_by_reals Z real th γθ ar seed vlev
  have vt := ja_mem_l S K βγ lev.2 vlev.2
  have lr : M.MemberSubset L R := fun b bl => (labels b bl).1
  obtain ⟨H,C,names⟩ := gh_construct_clopen_layer_names_with_base Z real idx ut tv
    ⟨R,rt',notRu⟩ ⟨T,vt,KP.mem_irrefl_d (ZF.modelsKP Z) T⟩ lr
    (by
      intro b bl
      rcases (labels b bl).2 with ⟨a,ar',p⟩ | ⟨a,ar',p⟩
      · exact ⟨a,ar',.inl p⟩
      · exact ⟨a,ar',.inr p⟩)
    bwf.function bwf.onto lit kf ko jf jo
  obtain ⟨E,Q,er,_,read,edge,wf⟩ := gh_forward_code Z real idx trV names.lower.function names.lower.onto
  have same a b (al : M.mem a L) (bl : M.mem b L) :
      Rd_entry_d a b P ↔ Rd_entry_d a b Q := by
    obtain ⟨x,_,ax⟩ := bwf.function.2.1 a al
    obtain ⟨y,_,by'⟩ := bwf.function.2.1 b bl
    exact (be a b x y ax by').trans (edge a b x y (names.retains a x ax) (names.retains b y by')).symm
  have noNew a b (aa : M.mem a R) (bl : M.mem b L) (ab : Rd_entry_d a b Q) : M.mem a L := by
    obtain ⟨x,_,ax⟩ := wf.function.2.1 a aa
    obtain ⟨y,yu,by'⟩ := bwf.function.2.1 b bl
    exact names.exclusive a x ax
      (bwf.transitive y yu x ((edge a b x y ax (names.retains b y by')).mp ab))
  have sub : M.MemberSubset B E := by
    intro c cb
    obtain ⟨a,ar',b,br',p⟩ := bc c cb
    have ab := (pread a b).mpr ⟨ar',br',c,p,cb⟩
    have ⟨al,bl⟩ := ends a b ab
    exact (gh_native_pair_truth Z real idx ar' br' p read).mp ((same a b al bl).mp ab)
  refine ⟨⟨ar,seed⟩,β,γ,T,V,H,C,B,L,P,U,F,E,Q,βγ,γθ,lim,lev,vlev,trT,tv,
    ⟨st,ready⟩,point,names,bp,sub,er,lr,ru,bwf,same,noNew,wf,edge,read,?_⟩
  intro Y by' ye
  obtain ⟨Q',_,qread⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := Y)
  have into a b (ab : Rd_entry_d a b Q') : Rd_entry_d a b Q := by
    obtain ⟨ar',br',c,p,cy⟩ := (qread a b).mp ab
    exact (read a b).mpr ⟨ar',br',c,p,ye c cy⟩
  have equiv a b (al : M.mem a L) (bl : M.mem b L) :
      Rd_entry_d a b P ↔ Rd_entry_d a b Q' := by
    constructor
    · intro ab
      obtain ⟨ar',br',c,p,cb⟩ := (pread a b).mp ab
      exact (qread a b).mpr ⟨ar',br',c,p,by' c cb⟩
    · intro ab
      exact (same a b al bl).mpr (into a b ab)
  exact ⟨Q',qread,fun y yr => gh_cover_of_protected_base Z real dc lr ru bwf be equiv
    (fun a b ar' bl ab => noNew a b ar' bl (into a b ab)) yr⟩


/-- Every intermediate word slice is genuinely well-founded and
retains the literal values of all canonical real names, not merely real
row existence. It may still lack outgoing-edge congruence or a ready
seed in the *whole* collapsed carrier. -/
theorem gh_collapse_retains_backbone_anchors {w R f g D E L P T F U : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (source : Wc_map_d R P T F)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (lr : M.MemberSubset L R) (ru : M.MemberSubset R U)
    (anchors : GhLiteralAnchors (M := M) w R f g F)
    (only : ∀ a x, Rd_entry_d a x F → M.mem x U → M.mem a L)
    (closed : ∀ a b, M.mem a R → M.mem b L → Rd_entry_d a b P → M.mem a L)
    (kept : ∀ a b, M.mem a L → M.mem b L → Rd_entry_d a b P →
      ∃ c, GhCodePair w f g a b c ∧ M.mem c D)
    {Y : M.Domain} (dy : M.MemberSubset D Y) (ye : M.MemberSubset Y E) :
    ∃ Q V H, Wc_map_d R Q V H ∧
      (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
      GhLiteralAnchors (M := M) w R f g H ∧ M.MemberSubset R V := by
  obtain ⟨Q,V,H,wf,qr,keep⟩ := gh_collapse_of_mono_slice Z source read lr closed kept dy ye
  have roots : GhLiteralAnchors (M := M) w R f g H := by
    intro x a xr pr
    have ax := anchors x a xr pr
    exact (keep a x (only a x ax (ru x xr))).mp ax
  refine ⟨Q,V,H,wf,qr,roots,?_⟩
  intro x xr
  obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx
    (fn0_of_function_l (ZF.modelsKP Z) ((real.2 x).mp xr)) idx.fst
  exact (wf.function.bound_l (roots x a xr pa)).2

/-- Keeping the original seed is substantively stronger than keeping
the real-name backbone. Even a protected partial graph that retains the
literal anchors and the seed continuously codes the seed parameter.
No global trace decoder on the presented graph is assumed. -/
theorem gh_protected_seed_implies_presented_parameter {w R θ f g E L P T F A S : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (pres : GhPresented Z w R θ E)
    (lr : M.MemberSubset L R) (wf : Wc_map_d L P T F)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    (anchors : GhLiteralAnchors (M := M) w R f g F)
    (seed : Seed (M := M) A R S) (st : M.mem S T) (ar : M.MemberSubset A R) :
    GhPresented Z w R θ A := by
  obtain ⟨p,pr,tc⟩ := seed
  have at' := wf.transitive S st A (tc.1 p tc.2.1 A ((pr A).mpr (.inl rfl)))
  obtain ⟨a,al,aa⟩ := wf.onto A at'
  have fr := (real.2 f).mpr (fn0_function_l (ZF.modelsKP Z) idx.fst)
  obtain ⟨D,sec,red⟩ := gh_pair_section_reduces Z real idx (lr a al) read
  obtain ⟨h,hmap,hit⟩ := gh_pair_map Z real idx fr
  have r : Reduces (M := M) w R A E := by
    apply reduces_trans Z real _ red
    refine ⟨h,hmap,?_⟩
    intro x xr y _ xy
    exact ((edge y a x A (anchors x y xr (hit x y xy)) aa).symm).trans (sec y).symm
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l J Z real.1 w
  exact gh_presented_down Z real ad dc th space pres
    ((gh_signed_iff_either_reduces Z real space ar).mpr (.inl r))


/-- No presented stage of a monotone decomposition can retain *all*
positive edges in the literal section of a nonpresented seed parameter.
It is enough to examine one column, not the whole lower Jensen level. -/
theorem gh_seed_section_stage_unbounded {w R θ f g E P T F A S stage : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (pres : GhPresented Z w R θ stage)
    (se : M.MemberSubset stage E)
    (wf : Wc_map_d R P T F)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    (anchors : GhLiteralAnchors (M := M) w R f g F)
    (seed : Seed (M := M) A R S) (st : M.mem S T) (ar : M.MemberSubset A R)
    (miss : ¬ GhPresented Z w R θ A) :
    ∃ b, M.mem b R ∧ Rd_entry_d b A F ∧
      ∃ x a c, M.mem x A ∧ GhCodePair w f g x f a ∧ GhCodePair w f g a b c ∧
        M.mem c E ∧ ¬ M.mem c stage := by
  obtain ⟨p,pr,tc⟩ := seed
  have at' := wf.transitive S st A (tc.1 p tc.2.1 A ((pr A).mpr (.inl rfl)))
  obtain ⟨b,br,ba⟩ := wf.onto A at'
  refine ⟨b,br,ba,?_⟩
  apply Classical.byContradiction
  intro bad
  apply miss
  obtain ⟨Q,_,qr⟩ := hc_name_edges Z (ω := w) (R := R) (f := f) (g := g) (E := stage)
  have fr := (real.2 f).mpr (fn0_function_l (ZF.modelsKP Z) idx.fst)
  obtain ⟨D,sec,red⟩ := gh_pair_section_reduces Z real idx br qr
  obtain ⟨h,hmap,hit⟩ := gh_pair_map Z real idx fr
  have r : Reduces (M := M) w R A stage := by
    apply reduces_trans Z real _ red
    refine ⟨h,hmap,?_⟩
    intro x xr a ra xa
    have ap := hit x a xa
    let K := ZF.modelsKP Z
    obtain ⟨c,pair⟩ := gh_codePair_exists Z real.1 idx
      (fn0_of_function_l K ((real.2 a).mp ra)) (fn0_of_function_l K ((real.2 b).mp br))
    have original := ((edge a b x A (anchors x a xr ap) ba).symm.trans
      (gh_native_pair_truth Z real idx ra br pair read))
    have lower := (sec a).trans (gh_native_pair_truth Z real idx ra br pair qr)
    refine (Iff.trans ?_ lower.symm)
    exact ⟨fun xA => Classical.byContradiction (fun noC =>
      bad ⟨x,a,c,xA,ap,pair,original.mp xA,noC⟩),fun cs' => original.mpr (se c cs')⟩
  obtain ⟨I,space⟩ := ZF.fseq_space_exists_l J Z real.1 w
  exact gh_presented_down Z real ad dc th space pres
    ((gh_signed_iff_either_reduces Z real space ar).mpr (.inl r))

#print axioms gh_anchored_clopen_jensen_source
#print axioms gh_collapse_retains_backbone_anchors
#print axioms gh_protected_seed_implies_presented_parameter
#print axioms gh_seed_section_stage_unbounded
end UltimateL.Intro.RankMarker
