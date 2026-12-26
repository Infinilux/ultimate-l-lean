import UltimateL_WoodinGHFlatOmegaOne
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g z A S β T F P Ω : M.Domain}
variable (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (th : Theta J R θ) (idx : Kc_index_d J w f g)

variable {B C D H U V L G : M.Domain}

include real ad dc th idx in
set_option maxHeartbeats 1000000 in
theorem gh_flat_native_from_test_keep {test : M.Domain → M.Domain → Prop} (tr : M.TransitiveSet T)
    (fn : M.IsSetFunctionFromTo J F R T) (onto : M.IsSetSurjectiveOnto J F R T)
    (mark : (∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x F)) (pr : GhBinaryTest Z w R θ test)
    (read : ∀ a b z y, Rd_entry_d a z F → Rd_entry_d b y F → (test a b ↔ M.mem z y)) :
    GhNativeAt Z w R θ f g T F := by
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
  refine ⟨E,Q,xp,wc,?_,actual,fun x xr a xa => mark x a xr xa⟩
  intro a b
  exact (code a b).trans (and_congr_right fun _ => and_congr_right fun _ => exists_congr fun _ => and_comm)

/- A partial chart can be completed at a fixed valid name, without
changing any real marks or introducing any false dependencies. -/
include real ad dc th idx in
set_option maxHeartbeats 2200000 in
theorem gh_flat_total_carrier_keep
    (tr : M.TransitiveSet C)
    (bound : ∀ p x, Rd_entry_d p x D → M.mem p R ∧ M.mem x C)
    (fn : ∀ p x y, Rd_entry_d p x D → Rd_entry_d p y D → x=y)
    (onto : M.IsSetSurjectiveOnto J D R C)
    (mark : ∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x D)
    (valid : GhPointclass Z w R θ (fun p => ∃ x, Rd_entry_d p x D))
    (ep : GhBinaryTest Z w R θ (GhMixedEdge (M:=M) D D)) :
    ∃ H, GhNativeAt Z w R θ f g C H ∧ GhFlatSub (M:=M) D H := by
  obtainₛ V,vr := ⟪a ∈ R | ∃ x, rd_entry0_sat_l(a,x,D)⟫
  have lp : GhPointclass Z w R θ (fun a => M.mem a V) :=
    gh_pc_congr Z valid fun a af => ((vr a).trans (and_iff_right ((real.2 _).mpr (fn0_function_l K af)))).symm
  obtain ⟨d,pair⟩ := gh_codePair_exists Z real.1 idx idx.fst idx.fst
  have dr := (real.2 _).mpr (fn0_function_l K pair.1)
  have df := mark _ _ ((real.2 _).mpr (fn0_function_l K idx.fst)) pair
  have dv := (vr _).mpr ⟨dr,f,df⟩
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have red : GhBinaryTest Z w R θ (GhNameFallback (M := M) V d) := by
    intro a b na nb
    have inV := gh_pc_subst Z real ad dc th (h := fun a => M.mem a V) na lp
    exact gh_pc_or Z real ad dc th (gh_pc_and Z real ad dc th inV (gh_pc_eq Z real ad dc th top nb na))
      (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th inV) (gh_pc_const Z real ad dc th top nb d))
  let rel a b p q := GhNameFallback (M:=M) V d a p ∧ GhNameFallback (M:=M) V d b q ∧
    GhMixedEdge (M:=M) D D p q
  let test a b := ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧ rel a b p q
  have pc : GhBinaryTest Z w R θ test := by
    intro A B na nb
    refine gh_pc_ex Z real ad dc th co (body := fun x p => ∃ q, M.mem q R ∧ rel (A x) (B x) p q) ?_
    refine gh_pc_ex Z real ad dc th co (body := fun x q => rel (A (l x)) (B (l x)) (r x) q) ?_
    have aa := gh_real_comp Z real co.2.1 co.1
    have ll := gh_real_comp Z real co.1 co.1
    exact gh_pc_and Z real ad dc th (red (gh_real_comp Z real na ll) aa)
      (gh_pc_and Z real ad dc th (red (gh_real_comp Z real nb ll) co.2.1) (ep aa co.2.1))
  have uniq {a p q} (ap : GhNameFallback (M:=M) V d a p) (aq : GhNameFallback (M:=M) V d a q) : p=q := by
    rcases ap with ⟨al,rfl⟩|⟨al,rfl⟩ <;> rcases aq with ⟨bl,rfl⟩|⟨bl,rfl⟩ <;>
      first | rfl | exact (al bl).elim | exact (bl al).elim
  have get a : ∃ p, M.mem p V ∧ GhNameFallback (M:=M) V d a p := by
    by_cases av : M.mem a V
    · exact ⟨a,av,.inl ⟨av,rfl⟩⟩
    · exact ⟨d,dv,.inr ⟨av,rfl⟩⟩
  obtainₛ (point) H,hh,rd := ⟪a ∈ R ↦ x ∈ C | ∃ p ∈ V, GhNameFallback(V,d,a,p) ∧ rd_entry0_sat_l(p,x,D)⟫ using J
  case value =>
    intro a _
    obtain ⟨p,pv,ap⟩ := get a
    obtain ⟨x,px⟩ := ((vr _).mp pv).2
    refine ⟨x,(bound _ _ px).2,⟨p,pv,ap,px⟩,?_⟩
    rintro y ⟨q,_,aq,qy⟩
    obtain rfl := uniq ap aq
    exact fn _ _ _ px qy
  have keep {a x} (ax : Rd_entry_d a x D) : Rd_entry_d a x H := by
    have ar := (bound _ _ ax).1
    have av := (vr _).mpr ⟨ar,x,ax⟩
    exact (rd _ _).mpr ⟨ar,a,av,.inl ⟨av,rfl⟩,ax⟩
  have surj : M.IsSetSurjectiveOnto J H R C := by
    intro x xc
    obtain ⟨p,pr,px⟩ := onto x xc
    exact ⟨p,pr,keep px⟩
  refine ⟨H,?_,fun _ _ => keep⟩
  have anchor x a (xr : M.mem x R) (xa : GhCodePair w f g x f a) := keep (mark x a xr xa)
  apply gh_flat_native_from_test_keep Z real ad dc th idx tr hh surj anchor (test:=test) @pc
  intro a b x y ax by'
  obtain ⟨_,p,_,ap,px⟩ := (rd _ _).mp ax
  obtain ⟨_,q,_,bq,qy⟩ := (rd _ _).mp by'
  constructor
  · rintro ⟨p',_,q',_,ap',bq',u,v,pu,qv,uv⟩
    obtain rfl := uniq ap ap'
    obtain rfl := uniq bq bq'
    obtain rfl := fn _ _ _ px pu
    obtain rfl := fn _ _ _ qy qv
    exact uv
  · exact fun xy => ⟨p,(bound _ _ px).1,q,(bound _ _ qy).1,ap,bq,x,y,px,qy,xy⟩

include real ad dc th idx in
set_option maxHeartbeats 2200000 in
theorem gh_flat_total_carrier
    (tr : M.TransitiveSet C)
    (bound : ∀ p x, Rd_entry_d p x D → M.mem p R ∧ M.mem x C)
    (fn : ∀ p x y, Rd_entry_d p x D → Rd_entry_d p y D → x=y)
    (onto : M.IsSetSurjectiveOnto J D R C)
    (mark : ∀ x a, M.mem x R → GhCodePair w f g x f a → Rd_entry_d a x D)
    (valid : GhPointclass Z w R θ (fun p => ∃ x, Rd_entry_d p x D))
    (ep : GhBinaryTest Z w R θ (GhMixedEdge (M:=M) D D)) :
    GhNativeCarrier Z w R θ f g C := by
  obtain ⟨H,chart,_⟩ := gh_flat_total_carrier_keep Z real ad dc th idx tr bound fn onto mark valid @ep
  obtain ⟨E,Q,pres,wc,read,edge,lit⟩ := gh_nativeAt_parts Z chart
  exact ⟨E,Q,H,pres,wc,read,edge,lit⟩

#print axioms gh_flat_total_carrier
end UltimateL.Intro.RankMarker
