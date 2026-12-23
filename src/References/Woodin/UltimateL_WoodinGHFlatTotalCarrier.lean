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

/- A partial chart can be completed at a fixed valid name, without
changing any real marks or introducing any false dependencies. -/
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
  apply gh_native_carrier_from_test Z real ad dc th idx tr hh surj (fun x a xr xa => keep (mark x a xr xa)) (test := test) @pc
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

#print axioms gh_flat_total_carrier
end UltimateL.Intro.RankMarker
