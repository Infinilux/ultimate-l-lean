import UltimateL_WoodinGHFlatRudTranslation
/-! The fixed operation tags act on actual codes, so the translated
evaluation step is one presented binary relation even in nonstandard
models. Its presentation is itself expressible in the object model. -/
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

variable {B C D H U : M.Domain}

def GhFlatTagged (w R z f g : M.Domain) (n : Nat) (test : M.Domain → M.Domain → Prop)
    (p q : M.Domain) : Prop :=
  ∃ i, M.mem i w ∧ ∃ t, M.mem t R ∧ GhOmegaRoute (M:=M) w R f g z i p t ∧ Num_d n i ∧ test t q

include real ad dc th idx in
theorem gh_flat_tag_pc {test : M.Domain → M.Domain → Prop}
    (n : Nat) (pc : GhBinaryTest Z w R θ test) :
    GhBinaryTest Z w R θ (GhFlatTagged (M:=M) w R z f g n test) := by
  obtain ⟨i,ni⟩ := num_exists_l K n
  have iw := num_mem_l Z.1 real.1 ni
  have tag : GhBinaryTest Z w R θ (GhOmegaRoute (M:=M) w R f g z i) :=
    @gh_omega_route_pointclass _ Z w R θ f g z real ad dc th idx i iw
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  intro p q pn qn
  apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body:=fun x t =>
    GhOmegaRoute (M:=M) w R f g z i (p x) t ∧ test t (q x))
    (gh_pc_and Z real ad dc th (tag (gh_real_comp Z real pn co.1) co.2.1)
      (pc co.2.1 (gh_real_comp Z real qn co.1))))
  intro x _
  constructor
  · rintro ⟨t,tr,pt,tq⟩
    exact ⟨i,iw,t,tr,pt,ni,tq⟩
  · rintro ⟨j,_,t,tr,pt,nj,tq⟩
    obtain rfl := num_unique_l Z.1 ni nj
    exact ⟨t,tr,pt,tq⟩

include real ad dc th idx in
set_option maxHeartbeats 2200000 in
theorem gh_flat_step_pc_of_match
    (chart : GhNativeAt Z w R θ f g U H)
    (base : GhBinaryTest Z w R θ (GhChartMatch (M:=M) F H))
    (leaf : GhBinaryTest Z w R θ (fun p q => ∃ X, GhJensenLeaf (M:=M) w z f g S B p X ∧ Rd_entry_d q X H))
    (sub : ∀ p x, Rd_entry_d p x D → M.mem x U)
    (pc : GhBinaryTest Z w R θ (GhChartMatch (M:=M) D H)) :
    GhBinaryTest Z w R θ (fun p q => ∃ y, GhFlatStep (M:=M) w R z f g S F B D p y ∧ Rd_entry_d q y H) := by
  let lit := GhChartMatch (M:=M) F H
  let ord p q := ∃ X, GhJensenLeaf (M:=M) w z f g S B p X ∧ Rd_entry_d q X H
  let op k p q := ∃ y, GhFlatApply (M:=M) k w R f g D p y ∧ Rd_entry_d q y H
  let tag := GhFlatTagged (M:=M) w R z f g
  have lc : GhBinaryTest Z w R θ lit := by
    intro a b an bn; exact base an bn
  have p₀ : GhBinaryTest Z w R θ (tag 0 lit) := by
    apply gh_flat_tag_pc Z real ad dc th idx
    exact @lc
  have p₁ : GhBinaryTest Z w R θ (tag 1 ord) := by
    apply gh_flat_tag_pc Z real ad dc th idx
    exact @leaf
  have each (k : Rd_sym) : GhBinaryTest Z w R θ (tag (pc_tag_l k+2) (op k)) := by
    apply gh_flat_tag_pc Z real ad dc th idx
    exact gh_flat_apply_pc Z real ad dc th chart sub @pc k
  intro p q pn qn
  have menu (L : List Rd_sym) : GhPointclass Z w R θ (fun x => ∃ k ∈ L,
      tag (pc_tag_l k + 2) (op k) (p x) (q x)) := by
    induction L with
    | nil =>
      apply gh_pc_congr Z (gh_pc_not Z real ad dc th (gh_pc_unconditional_top Z real ad dc th))
      intros; simp
    | cons k L ih =>
      apply gh_pc_congr Z (gh_pc_or Z real ad dc th (each k pn qn) ih)
      intro x _
      simp only [List.mem_cons]; grind
  apply gh_pc_congr Z (gh_pc_or Z real ad dc th (p₀ pn qn)
    (gh_pc_or Z real ad dc th (p₁ pn qn) (menu rd_menu_l)))
  intro x _
  constructor
  · rintro (⟨i,iw,t,tr,rt,n,y,ty,qy⟩|⟨i,iw,t,tr,rt,n,y,ty,qy⟩|⟨k,km,i,iw,t,tr,rt,n,y,ty,qy⟩)
    · exact ⟨y,⟨i,iw,t,tr,rt,.inl ⟨n,ty⟩⟩,qy⟩
    · exact ⟨y,⟨i,iw,t,tr,rt,.inr (.inl ⟨n,ty⟩)⟩,qy⟩
    · exact ⟨y,⟨i,iw,t,tr,rt,.inr (.inr ⟨k,km,n,ty⟩)⟩,qy⟩
  · rintro ⟨y,⟨i,iw,t,tr,rt,⟨n,ty⟩|⟨n,ty⟩|⟨k,km,n,ty⟩⟩,qy⟩
    · exact .inl ⟨i,iw,t,tr,rt,n,y,ty,qy⟩
    · exact .inr (.inl ⟨i,iw,t,tr,rt,n,y,ty,qy⟩)
    · exact .inr (.inr ⟨k,km,i,iw,t,tr,rt,n,y,ty,qy⟩)

include real ad dc th idx in
set_option maxHeartbeats 2200000 in
theorem gh_flat_step_pc
    (chart : GhNativeAt Z w R θ f g U H)
    (base : GhStageLift Z w R θ f g F H)
    (leaf : GhBinaryTest Z w R θ (fun p q => ∃ X, GhJensenLeaf (M:=M) w z f g S B p X ∧ Rd_entry_d q X H))
    (sub : ∀ p x, Rd_entry_d p x D → M.mem x U)
    (pc : GhBinaryTest Z w R θ (GhChartMatch (M:=M) D H)) :
    GhBinaryTest Z w R θ (fun p q => ∃ y, GhFlatStep (M:=M) w R z f g S F B D p y ∧ Rd_entry_d q y H) := by
  intro p q pn qn
  have b : GhBinaryTest Z w R θ (GhChartMatch (M:=M) F H) := by
    intro a t na nt; exact gh_stage_chart_match Z real ad dc th chart base na nt
  exact gh_flat_step_pc_of_match Z real ad dc th idx chart @b @leaf sub @pc pn qn

set_predicate GhFlatReadable / ghFlatReadable_m (w R θ f g D H) in M using Z :=
  ⟪∃ E, GhPresented(w,R,θ,E) ∧ ∀ p ∈ R, ∀ q ∈ R, GhLiftCell(w,f,g,E,p,q) ↔ GhChartMatch(D,H,p,q)⟫

include real ad dc th idx in
theorem gh_flat_pack (pc : GhBinaryTest Z w R θ (GhChartMatch (M:=M) D H)) :
    GhFlatReadable Z w R θ f g D H := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  obtain ⟨E,ep,hit⟩ := gh_pc_paired_image Z real ad dc th co (gh_pc_unconditional_top Z real ad dc th)
    (Q:=GhChartMatch (M:=M) D H) @pc f g
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  refine ⟨E,ep,fun p pr q qr => ⟨?_,?_⟩⟩
  · rintro ⟨c,ce,pq⟩
    obtain ⟨u,ur,v,vr,uv,m⟩ := (hit c pq.1).mp ce
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf _ pr) (rf _ qr) (rf _ ur) (rf _ vr) pq uv
    exact m
  · intro m
    obtain ⟨c,pq⟩ := gh_codePair_exists Z real.1 idx (rf _ pr) (rf _ qr)
    exact ⟨c,(hit c pq.1).mpr ⟨p,pr,q,qr,pq,m⟩,pq⟩

include real ad dc th in
theorem gh_flat_unpack (pc : GhFlatReadable Z w R θ f g D H) :
    GhBinaryTest Z w R θ (GhChartMatch (M:=M) D H) := by
  obtain ⟨E,ep,read⟩ := pc
  intro p q pn qn
  apply gh_pc_congr Z (@gh_presented_lift_cell_pc _ Z w R θ f g real ad dc th E ep p q pn qn)
  exact fun x xf => read _ ((real.2 _).mpr (fn0_function_l K (pn.2.2 _ xf)))
      _ ((real.2 _).mpr (fn0_function_l K (qn.2.2 _ xf)))

#print axioms gh_flat_step_pc
#print axioms gh_flat_pack
#print axioms gh_flat_unpack
end UltimateL.Intro.RankMarker
