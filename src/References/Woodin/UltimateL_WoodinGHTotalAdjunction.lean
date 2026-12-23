import UltimateL_WoodinGHRealWordRoutes
import UltimateL_WoodinGHInternalAdjunction
/-! An iterable successor closure with a *total* name map on all reals
and preservation of the original literal real anchors. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g P T F : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    {rel rule : M.Domain → M.Domain → Prop} {u : M.Domain → M.Domain}
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (rel a b ↔ M.mem x y))
    (sub : ∀ k, M.mem k R → M.MemberSubset (u k) T)
    (read : ∀ k b y, M.mem k R → Rd_entry_d b y F → (rule k b ↔ M.mem y (u k)))

set_predicate GhFullAdjMap / ghFullAdjMap_m (w R f g h F C a z) in M :=
  ⟪∃ p ∈ R, (GhOldRoute(w,R,f,g,h,a,p) ∧ rd_entry0_sat_l(p,z,F)) ∨
    (GhCodePair(w,f,g,p,g,a) ∧ rd_entry0_sat_l(p,z,C))⟫
private theorem gh_unused_route_tag {w f g : M.Domain} (hw : M.IsOmega w) (idx : Kc_index_d J w f g) :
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

include real ad dc th idx wf edge sub read in
set_option maxHeartbeats 2200000 in
theorem gh_adjoin_subset_family_total (er : GhBinaryTest Z w R θ rel) (pr : GhBinaryTest Z w R θ rule) :
    ∃ U X Q H, GhPresented Z w R θ X ∧
      (∀ y, M.mem y U ↔ M.mem y T ∨ ∃ k, M.mem k R ∧ y = u k) ∧
      Wc_map_d R Q U H ∧
      (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c X) ∧
      (∀ a b z y, Rd_entry_d a z H → Rd_entry_d b y H → (Rd_entry_d a b Q ↔ M.mem z y)) ∧
      (∀ p a z, M.mem p R → GhCodePair w f g p f a → Rd_entry_d a z F → Rd_entry_d a z H) := by
  obtain ⟨D,C,U,cf,_,cr,dr,un,tr⟩ := gh_internalize_presented_family Z real ad dc th idx wf sub read @pr
  obtain ⟨h,hf,hf',hg⟩ := gh_unused_route_tag Z real.1 idx
  have hr := (real.2 h).mpr (fn0_function_l K hf)
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have ff := fn0_function_l K wf.function
  have parse a z : GhFullAdjMap (M := M) w R f g h F C a z ↔ ∃ i : Bool, ∃ p,
      M.mem p R ∧ GhAdjRoute (M := M) w R f g h i a p ∧ GhAdjValue (M := M) F u i p z := by
    constructor
    · rintro ⟨p,pr',⟨old,pz⟩|⟨new',pz⟩⟩
      · exact ⟨false,p,pr',old,pz⟩
      · exact ⟨true,p,pr',new',(cr p pr' z).mp pz⟩
    · rintro ⟨i,p,pr',pi,pz⟩
      cases i
      · exact ⟨p,pr',Or.inl ⟨pi,pz⟩⟩
      · exact ⟨p,pr',Or.inr ⟨pi,(cr p pr' z).mpr pz⟩⟩
  obtainₛ (point) H,hh,hread := ⟪a ∈ R ↦ z ∈ U | GhFullAdjMap(w,R,f,g,h,F,C,a,z)⟫ using J
  case value =>
    intro a ar
    obtain ⟨i,p,pp,route⟩ := gh_route_total (w := w) f g h ar
    have exist' : ∃ z, M.mem z U ∧ GhAdjValue (M := M) F u i p z := by
      cases i
      · obtain ⟨z,zt,pz⟩ := ff.2.2 p pp
        exact ⟨z,(un _).mpr (.inl zt),pz⟩
      · exact ⟨u p,(un _).mpr (.inr ((dr _).mpr ⟨p,pp,rfl⟩)),rfl⟩
    obtain ⟨z,zu,pz⟩ := exist'
    refine ⟨z,zu,(parse a z).mpr ⟨i,p,pp,route,pz⟩,?_⟩
    intro t tm
    obtain ⟨j,q,qr,qr',qv⟩ := (parse _ _).mp tm
    obtain ⟨ij,pq⟩ := gh_route_unique Z real idx hr hg pp qr route qr'
    subst j; subst q
    cases i
    · exact ff.1.2 p z t pz qv
    · exact pz.trans qv.symm
  have entry {i a p z} (ar : M.mem a R) (pp : M.mem p R) (r : GhAdjRoute (M := M) w R f g h i a p)
      (pz : GhAdjValue (M := M) F u i p z) : Rd_entry_d a z H :=
    (hread a z).mpr ⟨ar,(parse _ _).mpr ⟨i,p,pp,r,pz⟩⟩
  have own {i a p z} (pp : M.mem p R) (rr : GhAdjRoute (M := M) w R f g h i a p) (az : Rd_entry_d a z H) :
      GhAdjValue (M := M) F u i p z := by
    obtain ⟨j,q,qr,qr',qv⟩ := (parse _ _).mp ((hread _ _).mp az).2
    obtain ⟨ij,pq⟩ := gh_route_unique Z real idx hr hg pp qr rr qr'
    subst j; subst q; exact qv
  have onto : M.IsSetSurjectiveOnto J H R U := by
    intro z zu
    rcases (un z).mp zu with zt|zd
    · obtain ⟨p,pp,pz⟩ := wf.onto z zt
      obtain ⟨a,r⟩ := gh_codePair_exists Z real.1 idx (rf p pp) hf
      have ar := (real.2 _).mpr (fn0_function_l K r.1)
      exact ⟨a,ar,entry (i := false) ar pp (Or.inl r) pz⟩
    · obtain ⟨p,pp,rfl⟩ := (dr z).mp zd
      obtain ⟨a,r⟩ := gh_codePair_exists Z real.1 idx (rf p pp) idx.snd
      have ar := (real.2 _).mpr (fn0_function_l K r.1)
      exact ⟨a,ar,entry (i := true) ar pp r rfl⟩
  obtain ⟨E,Q,es,_,code,actual,wc⟩ := gh_forward_code Z real idx tr hh onto
  let m := GhRoutedMatrix (M := M) w R f g h (GhAdjEdge (M := M) R rel rule)
  have correct {a b} (ar : M.mem a R) (br : M.mem b R) :
      m a b ↔ Rd_entry_d a b Q := by
    obtain ⟨z,_,az⟩ := hh.2.2 a ar
    obtain ⟨y,_,by'⟩ := hh.2.2 b br
    rw [actual a b z y az by']
    constructor
    · rintro ⟨i,j,p,pp,q,qr,pa,qb,r⟩
      exact (gh_adj_edge_iff Z wf edge sub read pp qr i j (own pp pa az) (own qr qb by')).mp r
    · intro mem
      obtain ⟨i,p,pp,pa⟩ := gh_route_total (w := w) f g h ar
      obtain ⟨j,q,qr,qb⟩ := gh_route_total (w := w) f g h br
      exact ⟨i,j,p,pp,q,qr,pa,qb,(gh_adj_edge_iff Z wf edge sub read pp qr i j (own pp pa az) (own qr qb by')).mpr mem⟩
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have mp : GhBinaryTest Z w R θ m := @gh_routed_matrix_pointclass _ Z w R θ f g h real ad dc th idx hr _
    (fun i j => @gh_adj_edge_pc _ Z w R θ real ad dc th rel rule @er @pr i j)
  obtain ⟨X,xp,hit⟩ := gh_pc_paired_image Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th) (Q := m) @mp f g
  have xs : M.MemberSubset X R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := xp
    exact fun z zx => ((law z).mp zx).1
  have eq : X = E := by
    apply Z.1.eq_of_same_members
    intro c
    by_cases cr' : M.mem c R
    · obtain ⟨a,b,af,bf,cc⟩ := gh_adj_unpair_real Z idx (rf c cr')
      have ar := (real.2 _).mpr (fn0_function_l K af)
      have br := (real.2 _).mpr (fn0_function_l K bf)
      constructor
      · intro xc
        obtain ⟨p,pp,q,qr,pq,rr⟩ := (hit c cc.1).mp xc
        obtain ⟨_,_,c',cc',ce⟩ := (code _ _).mp ((correct pp qr).mp rr)
        exact gh_pair_unique Z idx (rf p pp) (rf q qr) cc' pq ▸ ce
      · intro ce
        exact (hit c cc.1).mpr ⟨a,ar,b,br,cc,(correct ar br).mpr ((code _ _).mpr ⟨ar,br,c,cc,ce⟩)⟩
    · exact iff_of_false (fun cx => cr' (xs c cx)) (fun ce => cr' (es c ce))
  subst X
  refine ⟨U,E,Q,H,xp,fun z => (un z).trans (or_congr_right (dr z)),wc,code,actual,?_⟩
  intro p a z pp pa az
  have ar := (real.2 a).mpr (fn0_function_l K pa.1)
  have free : GhFreeRoute (M := M) w R f g h a := by
    constructor
    · rintro ⟨q,qr,t⟩
      exact hf' (gh_codePair_inj Z idx (rf q qr) hf (rf p pp) idx.fst t pa).2
    · rintro ⟨q,qr,t⟩
      exact (gh_index_distinct Z real.1 idx) (gh_codePair_inj Z idx (rf p pp) idx.fst (rf q qr) idx.snd pa t).2
  exact entry (i := false) ar ar (Or.inr ⟨rfl,free⟩) az

#print axioms gh_adjoin_subset_family_total
end UltimateL.Intro.RankMarker
