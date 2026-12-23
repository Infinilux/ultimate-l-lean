import UltimateL_WoodinGHOmegaNameRouteDef

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g e : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)

theorem gh_omega_route_total (ew : M.mem e w) {a : M.Domain} (ar : M.mem a R) :
    ∃ i, M.mem i w ∧ ∃ p, M.mem p R ∧ GhOmegaRoute (M := M) w R f g e i a p := by
  by_cases h : ∃ i, M.mem i w ∧ ∃ p, M.mem p R ∧ GhOmegaExplicit (M := M) w R f g i a p
  · obtain ⟨i,iw,p,pr,r⟩ := h
    exact ⟨i,iw,p,pr,.inl r⟩
  · exact ⟨e,ew,a,ar,.inr ⟨rfl,rfl,h⟩⟩

include Z real idx in
theorem gh_omega_route_unique {a p q i j : M.Domain} (pr : M.mem p R) (qr : M.mem q R)
    (pi : GhOmegaRoute (M := M) w R f g e i a p)
    (qj : GhOmegaRoute (M := M) w R f g e j a q) : i = j ∧ p = q := by
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  rcases pi with ⟨t,tr,k,kr,ta,kt,iw,lk⟩|⟨rfl,rfl,no⟩
  · rcases qj with ⟨u,ur,l,lr,ua,lu,jw,ll⟩|⟨_,_,no⟩
    · obtain ⟨rfl,_⟩ := gh_codePair_inj Z idx (rf t tr) idx.snd (rf u ur) idx.snd ta ua
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf k kr) (rf p pr) (rf l lr) (rf q qr) kt lu
      obtain ⟨b,_,bw⟩ := real.1.1.1
      exact ⟨(fn0_function_l K (rf k kr)).1.2 b i j (lk b bw) (ll b bw),rfl⟩
    · exact (no ⟨i,iw,p,pr,t,tr,k,kr,ta,kt,iw,lk⟩).elim
  · rcases qj with ⟨u,ur,l,lr,ua,lu,jw,ll⟩|⟨rfl,rfl,_⟩
    · exact (no ⟨j,jw,q,qr,u,ur,l,lr,ua,lu,jw,ll⟩).elim
    · exact ⟨rfl,rfl⟩

include Z real idx in
theorem gh_omega_route_onto {i p : M.Domain} (iw : M.mem i w) (pr : M.mem p R) :
    ∃ a, M.mem a R ∧ GhOmegaRoute (M := M) w R f g e i a p := by
  have fr a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  obtain ⟨k,kf,kread⟩ := fn0_constant_l K (A := w) iw
  obtain ⟨t,kt⟩ := gh_codePair_exists Z real.1 idx kf (fn0_of_function_l K ((real.2 p).mp pr))
  obtain ⟨a,ta⟩ := gh_codePair_exists Z real.1 idx kt.1 idx.snd
  exact ⟨a,fr a ta.1,.inl ⟨t,fr t kt.1,k,fr k kf,ta,kt,iw,fun j jw => (kread j i).mpr ⟨jw,rfl⟩⟩⟩

include Z real idx in
theorem gh_omega_route_literal {x a : M.Domain} (xr : M.mem x R)
    (pair : GhCodePair w f g x f a) : GhOmegaRoute (M := M) w R f g e e a a := by
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  refine .inr ⟨rfl,rfl,?_⟩
  rintro ⟨i,iw,p,pr,t,tr,k,kr,ta,kt,ik⟩
  exact gh_index_distinct Z real.1 idx (gh_codePair_inj Z idx (rf x xr) idx.fst (rf t tr) idx.snd pair ta).2

include Z real ad dc th in
private theorem omega_constant_tag_pc {i : M.Domain} (iw : M.mem i w) :
    GhPointclass Z w R θ (GhOmegaConstant (M := M) w i) := by
  obtain ⟨k,kf,atK⟩ := fn0_constant_l K (A := w) iw
  have top := gh_pc_unconditional_top Z real ad dc th
  apply gh_pc_congr Z (gh_pc_const Z real ad dc th top (gh_real_id Z real) k)
  intro x xf
  constructor
  · rintro rfl
    exact ⟨iw,fun j jw => (atK j i).mpr ⟨jw,rfl⟩⟩
  · intro hx
    apply xf.ext_l Z.1 kf
    intro j jw
    exact ⟨i,hx.2 j jw,(atK j i).mpr ⟨jw,rfl⟩⟩

include Z real ad dc th in
private theorem omega_some_constant_tag_pc :
    GhPointclass Z w R θ (fun k => ∃ i, M.mem i w ∧ GhOmegaConstant (M := M) w i k) := by
  obtainₛ A,a := ⟪k ∈ R | ∃ i ∈ w, GhOmegaConstant(w,i,k)⟫
  refine gh_pc_closed Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) (A := A)
    (fun k kf => (a k).trans (and_iff_right ((real.2 k).mpr (fn0_function_l K kf)))) ?_
  intro k kf approx
  obtain ⟨o,_,ow⟩ := real.1.1.1
  obtain ⟨d,dw,kd⟩ := kf.2.1 o ow
  refine ⟨d,dw,dw,?_⟩
  intro j jw
  obtain ⟨β,ob,bw⟩ := real.1.1.2 o ow
  obtain ⟨γ,jg,gw⟩ := real.1.1.2 j jw
  obtain ⟨m,mw,bm,gm⟩ := gh_max_nat Z (real.1.isOrdinal K) bw gw
  obtain ⟨p,pf,near,i,_,_,h⟩ := approx m mw
  have pd := (near o (bm o ob.predecessor_mem) d).mp kd
  have eq := (fn0_function_l K pf).1.2 o d i pd (h o ow)
  exact (near j (gm j jg.predecessor_mem) d).mpr (eq.symm ▸ h j jw)

include Z real ad dc th idx in
set_option maxHeartbeats 2100000 in
theorem gh_omega_route_pointclass {i : M.Domain} (iw : M.mem i w) :
    GhBinaryTest Z w R θ (GhOmegaRoute (M := M) w R f g e i) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  have routed {H : M.Domain → Prop} (hp : GhPointclass Z w R θ H) :
      GhBinaryTest Z w R θ (fun a p => ∃ t, M.mem t R ∧ ∃ k, M.mem k R ∧
        GhCodePair w f g t g a ∧ GhCodePair w f g k p t ∧ H k) := by
    have inner : GhBinaryTest Z w R θ (fun t p => ∃ k, M.mem k R ∧ GhCodePair w f g k p t ∧ H k) := by
      intro T P nt np
      exact gh_pc_ex Z real ad dc th co
        (body := fun x k => GhCodePair w f g k (P x) (T x) ∧ H k)
        (gh_pc_and Z real ad dc th
          (gh_pc_name_pair Z real ad dc th top co.2.1 (gh_real_comp Z real np co.1)
            (gh_real_comp Z real nt co.1) f g) (gh_pc_subst Z real ad dc th co.2.1 hp))
    intro A P na np
    refine gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body := fun x t =>
      GhCodePair w f g t g (A x) ∧ ∃ k, M.mem k R ∧ GhCodePair w f g k (P x) t ∧ H k)
      (gh_pc_and Z real ad dc th (gh_pc_name_tag Z real ad dc th co top co.2.1
        (gh_real_comp Z real na co.1) f g g gr) (inner co.2.1 (gh_real_comp Z real np co.1)))) ?_
    exact fun x _ => ⟨fun ⟨t,tr,qt,k,kr,kp,h⟩ => ⟨t,tr,k,kr,qt,kp,h⟩,
      fun ⟨t,tr,k,kr,qt,kp,h⟩ => ⟨t,tr,qt,k,kr,kp,h⟩⟩
  have explicit : GhBinaryTest Z w R θ (GhOmegaExplicit (M := M) w R f g i) :=
    routed (omega_constant_tag_pc Z real ad dc th iw)
  have any' : GhBinaryTest Z w R θ (fun a p => ∃ t, M.mem t R ∧ ∃ k, M.mem k R ∧
      GhCodePair w f g t g a ∧ GhCodePair w f g k p t ∧
        ∃ j, M.mem j w ∧ GhOmegaConstant (M := M) w j k) :=
    routed (omega_some_constant_tag_pc Z real ad dc th)
  have any : GhPointclass Z w R θ (fun a =>
      ∃ j, M.mem j w ∧ ∃ p, M.mem p R ∧ GhOmegaExplicit (M := M) w R f g j a p) := by
    apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body := fun a p =>
      ∃ t, M.mem t R ∧ ∃ k, M.mem k R ∧ GhCodePair w f g t g a ∧ GhCodePair w f g k p t ∧
        ∃ j, M.mem j w ∧ GhOmegaConstant (M := M) w j k) (any' co.1 co.2.1))
    exact fun a _ => ⟨fun ⟨p,pr,t,tr,k,kr,ta,kt,j,jw,kk⟩ => ⟨j,jw,p,pr,t,tr,k,kr,ta,kt,kk⟩,
      fun ⟨j,jw,p,pr,t,tr,k,kr,ta,kt,kk⟩ => ⟨p,pr,t,tr,k,kr,ta,kt,j,jw,kk⟩⟩
  intro A P na np
  by_cases ee : i = e
  · apply gh_pc_congr Z (gh_pc_or Z real ad dc th (explicit na np)
      (gh_pc_and Z real ad dc th (gh_pc_eq Z real ad dc th top na np)
        (gh_pc_not Z real ad dc th (gh_pc_subst Z real ad dc th na any))))
    exact fun a _ => ⟨fun h => h.elim Or.inl (fun hp => .inr ⟨ee,hp⟩),
      fun h => h.elim Or.inl (fun he => .inr he.2)⟩
  · apply gh_pc_congr Z (explicit na np)
    exact fun a _ => ⟨Or.inl, fun h => h.resolve_right (fun he => ee he.1)⟩

#print axioms gh_omega_route_total
#print axioms gh_omega_route_unique
#print axioms gh_omega_route_onto
#print axioms gh_omega_route_literal

#print axioms gh_omega_route_pointclass
end UltimateL.Intro.RankMarker
