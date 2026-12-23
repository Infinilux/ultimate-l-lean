import UltimateL_WoodinGHPresentedAdjunction
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g h : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    (hr : M.mem h R) (hg : h ≠ g)

set_predicate GhFreeRoute / ghFreeRoute_m (w R f g h a) in M :=
  ⟪(¬ ∃ p ∈ R, GhCodePair(w,f,g,p,h,a)) ∧ (¬ ∃ p ∈ R, GhCodePair(w,f,g,p,g,a))⟫
set_predicate GhOldRoute / ghOldRoute_m (w R f g h a p) in M :=
  ⟪GhCodePair(w,f,g,p,h,a) ∨ (GhEqual(a,p) ∧ GhFreeRoute(w,R,f,g,h,a))⟫

def GhAdjRoute (w R f g h : M.Domain) : Bool → M.Domain → M.Domain → Prop
  | false, a, p => GhOldRoute (M := M) w R f g h a p
  | true, a, p => GhCodePair w f g p g a

theorem gh_route_total {a : M.Domain} (f g h : M.Domain) (ar : M.mem a R) :
    ∃ i : Bool, ∃ p, M.mem p R ∧ GhAdjRoute (M := M) w R f g h i a p := by
  by_cases old : ∃ p, M.mem p R ∧ GhCodePair w f g p h a
  · obtain ⟨p,pr,cc⟩ := old; exact ⟨false,p,pr,Or.inl cc⟩
  by_cases nw : ∃ p, M.mem p R ∧ GhCodePair w f g p g a
  · obtain ⟨p,pr,cc⟩ := nw; exact ⟨true,p,pr,cc⟩
  exact ⟨false,a,ar,Or.inr ⟨rfl,old,nw⟩⟩

include real idx hr hg in
theorem gh_route_unique {a p q : M.Domain} {i j : Bool} (pr : M.mem p R) (qr : M.mem q R)
    (s : GhAdjRoute (M := M) w R f g h i a p) (t : GhAdjRoute (M := M) w R f g h j a q) :
    i=j ∧ p=q := by
  have rf z (zr : M.mem z R) := fn0_of_function_l K ((real.2 z).mp zr)
  have hf := rf h hr
  cases i <;> cases j
  · rcases s with sh|⟨sp,sn⟩ <;> rcases t with th'|⟨tp,tn⟩
    · exact ⟨rfl,(gh_codePair_inj Z idx (rf _ pr) hf (rf _ qr) hf sh th').1⟩
    · exact (tn.1 ⟨p,pr,sh⟩).elim
    · exact (sn.1 ⟨q,qr,th'⟩).elim
    · exact ⟨rfl,sp.symm.trans tp⟩
  · rcases s with sh|⟨_,sn⟩
    · exact (hg (gh_codePair_inj Z idx (rf _ pr) hf (rf _ qr) idx.snd sh t).2).elim
    · exact (sn.2 ⟨q,qr,t⟩).elim
  · rcases t with th'|⟨_,tn⟩
    · exact (hg (gh_codePair_inj Z idx (rf _ qr) hf (rf _ pr) idx.snd th' s).2).elim
    · exact (tn.2 ⟨p,pr,s⟩).elim
  · exact ⟨rfl,(gh_codePair_inj Z idx (rf _ pr) idx.snd (rf _ qr) idx.snd s t).1⟩

include real ad dc th idx hr in
theorem gh_route_pointclass (i : Bool) : GhBinaryTest Z w R θ (GhAdjRoute (M := M) w R f g h i) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  intro A B na nb
  cases i
  · have anyT tag (tr : M.mem tag R) : GhPointclass Z w R θ (fun x => ∃ p, M.mem p R ∧ GhCodePair w f g p tag (A x)) :=
      gh_pc_ex Z real ad dc th co (body := fun x p => GhCodePair w f g p tag (A x))
        (gh_pc_name_tag Z real ad dc th co top co.2.1 (gh_real_comp Z real na co.1) f g tag tr)
    exact gh_pc_or Z real ad dc th (gh_pc_name_tag Z real ad dc th co top nb na f g h hr)
      (gh_pc_and Z real ad dc th (gh_pc_eq Z real ad dc th top na nb)
        (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (anyT h hr))
          (gh_pc_not Z real ad dc th (anyT g gr))))
  · exact gh_pc_name_tag Z real ad dc th co top nb na f g g gr

def GhRoutedMatrix (w R f g h : M.Domain) (edge : Bool → Bool → M.Domain → M.Domain → Prop)
    (a b : M.Domain) : Prop :=
  ∃ i j : Bool, ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧ GhAdjRoute (M := M) w R f g h i a p ∧
    GhAdjRoute (M := M) w R f g h j b q ∧ edge i j p q

include real ad dc th idx hr in
set_option maxHeartbeats 1600000 in
theorem gh_routed_matrix_pointclass {e : Bool → Bool → M.Domain → M.Domain → Prop}
    (ep : ∀ i j, GhBinaryTest Z w R θ (e i j)) :
    GhBinaryTest Z w R θ (GhRoutedMatrix (M := M) w R f g h e) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have bol {h : Bool → M.Domain → Prop} (p : ∀ i, GhPointclass Z w R θ (h i)) :
      GhPointclass Z w R θ (fun x => ∃ i, h i x) := by
    apply gh_pc_congr Z (gh_pc_or Z real ad dc th (p false) (p true))
    intro x _
    exact ⟨fun h => h.elim (fun u => ⟨false,u⟩) (fun u => ⟨true,u⟩),
      fun ⟨i,h⟩ => by cases i <;> first | exact Or.inl h | exact Or.inr h⟩
  intro A B na nb
  apply bol
  intro i
  apply bol
  intro j
  let step x p q := GhAdjRoute (M := M) w R f g h i (A x) p ∧
    GhAdjRoute (M := M) w R f g h j (B x) q ∧ e i j p q
  refine gh_pc_ex Z real ad dc th co (body := fun x p => ∃ q, M.mem q R ∧ step x p q) ?_
  refine gh_pc_ex Z real ad dc th co (body := fun x q => step (l x) (r x) q) ?_
  have aa := gh_real_comp Z real co.2.1 co.1
  have ll := gh_real_comp Z real co.1 co.1
  exact gh_pc_and Z real ad dc th (gh_route_pointclass Z real ad dc th idx hr i (gh_real_comp Z real na ll) aa)
    (gh_pc_and Z real ad dc th (gh_route_pointclass Z real ad dc th idx hr j (gh_real_comp Z real nb ll) co.2.1)
      (ep i j aa co.2.1))

#print axioms gh_routed_matrix_pointclass
end UltimateL.Intro.RankMarker
