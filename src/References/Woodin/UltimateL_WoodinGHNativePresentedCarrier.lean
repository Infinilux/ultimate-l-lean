import UltimateL_WoodinGHTotalAdjunction
import UltimateL_WoodinGHAnchorExact
/-! Fully named transitive carriers with a genuine homogeneous edge
code; packaging and assembling marks on previously unused names. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g E P T F L : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

def GhNativeCarrier (w R θ f g T : M.Domain) : Prop :=
  ∃ E P F, GhPresented Z w R θ E ∧ Wc_map_d R P T F ∧
    (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c E) ∧
    (∀ a b z y, Rd_entry_d a z F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem z y)) ∧ (∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x F)

include real ad dc th idx in
set_option maxHeartbeats 1000000 in
theorem gh_native_carrier_from_test {test : M.Domain → M.Domain → Prop} (tr : M.TransitiveSet T)
    (fn : M.IsSetFunctionFromTo J F R T) (onto : M.IsSetSurjectiveOnto J F R T)
    (mark : (∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x F)) (pr : GhBinaryTest Z w R θ test)
    (read : ∀ a b z y, Rd_entry_d a z F → Rd_entry_d b y F → (test a b ↔ M.mem z y)) :
    GhNativeCarrier Z w R θ f g T := by
  obtain ⟨E,Q,es,_,code,actual,wc⟩ := gh_forward_code Z real idx tr fn onto
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  obtain ⟨X,xp,hit⟩ := gh_pc_paired_image Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th) (Q := test) @pr f g
  have xs : M.MemberSubset X R := by
    obtain ⟨_,_,_,_,_,_,law⟩ := xp; exact fun z zx => ((law z).mp zx).1
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have eqr a b (ar : M.mem a R) (br : M.mem b R) : test a b ↔ Rd_entry_d a b Q := by
    obtain ⟨z,_,az⟩ := fn.2.2 a ar
    obtain ⟨y,_,by'⟩ := fn.2.2 b br
    exact (read _ _ _ _ az by').trans (actual _ _ _ _ az by').symm
  have eq : X=E := by
    apply Z.1.eq_of_same_members
    intro c
    by_cases cr : M.mem c R
    · obtain ⟨a,b,af,bf,cc⟩ := gh_adj_unpair_real Z idx (rf c cr)
      have ar := (real.2 _).mpr (fn0_function_l K af)
      have br := (real.2 _).mpr (fn0_function_l K bf)
      constructor
      · intro xc
        obtain ⟨p,pp,q,qr,pq,rr⟩ := (hit c cc.1).mp xc
        obtain ⟨_,_,c',cc',ce⟩ := (code _ _).mp ((eqr _ _ pp qr).mp rr)
        exact gh_pair_unique Z idx (rf p pp) (rf q qr) cc' pq ▸ ce
      · intro ce
        exact (hit c cc.1).mpr ⟨a,ar,b,br,cc,(eqr _ _ ar br).mpr ((code _ _).mpr ⟨ar,br,c,cc,ce⟩)⟩
    · exact iff_of_false (fun cx => cr (xs c cx)) (fun ce => cr (es c ce))
  subst X
  exact ⟨E,Q,F,xp,wc,code,actual,mark⟩

set_predicate GhNameFallback / ghNameFallback_m (L d a p) in M :=
  ⟪(a ∈ L ∧ GhEqual(p,a)) ∨ (a ∉ L ∧ GhEqual(p,d))⟫

include real ad dc th idx in
set_option maxHeartbeats 1600000 in
theorem gh_totalize_presented_core (lr : M.MemberSubset L R) (lp : GhPointclass Z w R θ (fun a => M.mem a L))
    (ll : ∃ d, M.mem d L) (pres : GhPresented Z w R θ E) (wf : Wc_map_d L P T F)
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b z y, Rd_entry_d a z F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem z y))
    (mark : (∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x F)) :
    GhNativeCarrier Z w R θ f g T := by
  obtain ⟨d,dl⟩ := ll
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have red : GhBinaryTest Z w R θ (GhNameFallback (M := M) L d) := by
    intro a b na nb
    have inL := gh_pc_subst Z real ad dc th (h := fun a => M.mem a L) na lp
    exact gh_pc_or Z real ad dc th (gh_pc_and Z real ad dc th inL (gh_pc_eq Z real ad dc th top nb na))
      (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th inL) (gh_pc_const Z real ad dc th top nb d))
  let test a b := ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧ GhNameFallback (M := M) L d a p ∧
    GhNameFallback (M := M) L d b q ∧ Rd_entry_d p q P
  have ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) := @gh_presented_edges_pc _ Z w R θ f g E real ad dc th _ pres read
  have pc : GhBinaryTest Z w R θ test := by
    intro A B na nb
    let step x p q := GhNameFallback (M := M) L d (A x) p ∧ GhNameFallback (M := M) L d (B x) q ∧ Rd_entry_d p q P
    refine gh_pc_ex Z real ad dc th co (body := fun x p => ∃ q, M.mem q R ∧ step x p q) ?_
    refine gh_pc_ex Z real ad dc th co (body := fun x q => step (l x) (r x) q) ?_
    have aa := gh_real_comp Z real co.2.1 co.1
    have ll' := gh_real_comp Z real co.1 co.1
    exact gh_pc_and Z real ad dc th (red (gh_real_comp Z real na ll') aa)
      (gh_pc_and Z real ad dc th (red (gh_real_comp Z real nb ll') co.2.1) (ep aa co.2.1))
  have ex a : ∃ p, M.mem p L ∧ GhNameFallback (M := M) L d a p := by
    by_cases al : M.mem a L
    · exact ⟨a,al,Or.inl ⟨al,rfl⟩⟩
    · exact ⟨d,dl,Or.inr ⟨al,rfl⟩⟩
  have uniq {a p q} (ap : GhNameFallback (M := M) L d a p) (aq : GhNameFallback (M := M) L d a q) : p=q := by
    rcases ap with ⟨al,rfl⟩|⟨al,rfl⟩ <;> rcases aq with ⟨bl,rfl⟩|⟨bl,rfl⟩ <;> first | rfl | exact (al bl).elim | exact (bl al).elim
  have ff := fn0_function_l K wf.function
  obtainₛ (point) H,hh,rd := ⟪a ∈ R ↦ z ∈ T | ∃ p ∈ L, GhNameFallback(L,d,a,p) ∧ rd_entry0_sat_l(p,z,F)⟫ using J
  case value =>
    intro a _
    obtain ⟨p,pl,ap⟩ := ex a
    obtain ⟨z,zt,pz⟩ := ff.2.2 p pl
    refine ⟨z,zt,⟨p,pl,ap,pz⟩,?_⟩
    rintro t ⟨q,ql,aq,qt⟩
    obtain rfl := uniq ap aq
    exact ff.1.2 p z t pz qt
  have keep {a z} (az : Rd_entry_d a z F) : Rd_entry_d a z H := by
    have al := ff.input_mem_of_pairMember az
    exact (rd _ _).mpr ⟨lr a al,a,al,Or.inl ⟨al,rfl⟩,az⟩
  have onto : M.IsSetSurjectiveOnto J H R T := by
    intro z zt
    obtain ⟨a,al,az⟩ := wf.onto z zt
    exact ⟨a,lr a al,keep az⟩
  apply gh_native_carrier_from_test Z real ad dc th idx wf.transitive hh onto (fun x a xr xa => keep (mark x a xr xa)) (test := test) @pc
  intro a b z y az by'
  obtain ⟨_,p,pl,ap,pz⟩ := (rd _ _).mp az
  obtain ⟨_,q,ql,bq,qy⟩ := (rd _ _).mp by'
  constructor
  · rintro ⟨p',_,q',_,ap',bq',ab⟩
    obtain rfl := uniq ap ap'
    obtain rfl := uniq bq bq'
    exact (edge p q z y pz qy).mp ab
  · exact fun zy => ⟨p,lr p pl,q,lr q ql,ap,bq,(edge p q z y pz qy).mpr zy⟩

include real ad dc th idx in
theorem gh_native_real_core : ∃ T, M.MemberSubset R T ∧ GhNativeCarrier Z w R θ f g T := by
  obtain ⟨E,L,P,T,F,pres,_,_,rd,lr,_,allR,wf,edge,anchor,_,_⟩ := gh_presented_protected_real_base_spec Z real ad dc th idx
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  obtain ⟨a,fa⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.fst
  have nonempty := (wf.function.bound_l (anchor f a fr fa)).1
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have term t (tr : M.mem t R) : GhPointclass Z w R θ (fun a => ∃ p, M.mem p R ∧ GhCodePair w f g p t a) :=
    gh_pc_ex Z real ad dc th co (body := fun a p => GhCodePair w f g p t a)
      (gh_pc_name_tag Z real ad dc th co top co.2.1 co.1 f g t tr)
  have lp := gh_pc_congr Z (gh_pc_or Z real ad dc th (term f fr) (term g gr)) (k := fun a => M.mem a L) (fun x xf =>
    ⟨fun hx => (lr x).mpr ⟨(real.2 x).mpr (fn0_function_l K xf),hx⟩,fun hx => ((lr x).mp hx).2⟩)
  exact ⟨T,allR,gh_totalize_presented_core Z real ad dc th idx (fun x xl => ((lr x).mp xl).1)
    lp ⟨a,nonempty⟩ pres wf rd edge anchor⟩

#print axioms gh_native_real_core
end UltimateL.Intro.RankMarker
