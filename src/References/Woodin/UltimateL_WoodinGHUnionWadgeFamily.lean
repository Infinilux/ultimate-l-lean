import UltimateL_WoodinGHUnionCover
import UltimateL_WoodinGHConeRankHits

/-! One real parameter space for all signed continuous preimages of an SCS set. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

include real ad dc th in
set_option maxHeartbeats 4200000 in
theorem gh_union_signed_codes (space : Fseq_space_d J w w I) (pres : GhPresented Z w R θ B) :
    ∃ P, GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) ∧
      ∀ Y, GhSignedReducible Z R I Y B → ∃ a, M.mem a R ∧
        ∀ x, M.mem x R → (Rd_entry_d a x P ↔ M.mem x Y) := by
  have top := gh_pc_unconditional_top Z real ad dc th
  obtain ⟨L,resp,ev⟩ := gh_pc_responses Z real ad dc th top
  obtain ⟨d,d',_,_,tags⟩ := gh_tags Z real
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  obtainₛ P,_rel,read := ⟪a,x ∈ R | ∃ c ∈ R, ∃ s ∈ R, GhSplit(w,a,c,s) ∧
    ∃ z ∈ R, GhRun(L,c,x,z) ∧ (z ∈ B ↔ GhEqual(s,d))⟫ using J
  have law a x c s (ar : M.mem a R) (xr : M.mem x R) (cr : M.mem c R) (sr : M.mem s R)
      (sp : GhSplit Z w a c s) : Rd_entry_d a x P ↔
        ∃ z, M.mem z R ∧ GhRun (M:=M) L c x z ∧ (M.mem z B ↔ s=d) := by
    refine (read a x).trans ⟨?_,fun h => ⟨ar,xr,c,cr,s,sr,sp,h⟩⟩
    rintro ⟨_,_,u,_,v,_,sp',h⟩
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 sp sp'
    exact h
  refine ⟨P,?_,?_⟩
  · intro α β na nb
    have mem : GhPointclass Z w R θ (fun z => M.mem z B) := ⟨B,pres,fun _ _ => Iff.rfl⟩
    have ax := gh_real_comp Z real na co.1
    have bx := gh_real_comp Z real nb co.1
    have run := ev (gh_real_comp Z real co.1 ax) bx co.2.1
    have pc := gh_pc_iff Z real ad dc th (gh_pc_subst Z real ad dc th co.2.1 mem)
      (gh_pc_const Z real ad dc th top (gh_real_comp Z real co.2.1 ax) d)
    apply gh_pc_congr Z (gh_pc_ex Z real ad dc th co (body:=fun t z =>
      GhRun (M:=M) L (l (α t)) (β t) z ∧ (M.mem z B ↔ r (α t)=d))
      (gh_pc_and Z real ad dc th run pc))
    intro t tf
    have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
    have af := na.2.2 t tf
    exact (law _ _ _ _ (rr af) (rr (nb.2.2 t tf)) (rr (co.1.2.2 _ af))
      (rr (co.2.1.2.2 _ af)) (spl _ af)).symm
  intro Y red
  obtain ⟨f,s,sr,cf,pre⟩ : ∃ f s, M.mem s R ∧ Cont_d J I R f ∧
      ∀ p, M.mem p R → (M.mem p Y ↔ ∃ z, M.mem z R ∧ Rd_entry_d p z f ∧ (M.mem z B ↔ s=d)) := by
    rcases red with ⟨f,cf,pre⟩|⟨X,f,neg,cf,pre⟩
    · refine ⟨f,d,tags.ar,cf,fun p pr => (pre p).trans ((and_iff_right pr).trans ?_)⟩
      exact ⟨fun ⟨z,pz,zb⟩ => ⟨z,cf.1.output_mem_of_pairMember pz,pz,iff_of_true zb rfl⟩,
        fun ⟨z,_,pz,zb⟩ => ⟨z,pz,zb.mpr rfl⟩⟩
    · refine ⟨f,d',tags.br,cf,fun p pr => (pre p).trans ((and_iff_right pr).trans ?_)⟩
      exact ⟨fun ⟨z,pz,zx⟩ => ⟨z,cf.1.output_mem_of_pairMember pz,pz,
        iff_of_false ((neg _).mp zx).2 (Ne.symm tags.ab)⟩,fun ⟨z,zr,pz,zb⟩ =>
        ⟨z,pz,(neg z).mpr ⟨zr,fun zB => tags.ab (zb.mp zB).symm⟩⟩⟩
  obtain ⟨c,cr,run⟩ := resp f ((gh_continuous_iff_prefix_map Z real space).mp cf)
  obtain ⟨a,ar,sp⟩ := gh_split_pair Z real cr sr
  refine ⟨a,ar,fun x xr => (law a x c s ar xr cr sr sp).trans (Iff.trans ?_ (pre x xr).symm)⟩
  exact exists_congr fun z => and_congr_right fun zr => and_congr (run x z xr zr) Iff.rfl

include real ad dc th in
theorem gh_union_wadge_bounded (space : Fseq_space_d J w w I)
    (ok : M.IsOrdinal κ) (norm : GhPresentedNorm Z w R θ κ) (pres : GhPresented Z w R θ B)
    (bounded : ∀ i, M.mem i κ → ∀ Y, GhIndexCell (M:=M) R W i Y → GhSignedReducible Z R I Y B)
    (join : GhIndexUnion (M:=M) R W κ E) : GhPresented Z w R θ E := by
  obtain ⟨P,ep,codes⟩ := gh_union_signed_codes Z real ad dc th space pres
  apply gh_union_cover Z real ad dc th ok norm @ep _ join
  intro i ik
  obtain ⟨Y,cell⟩ := gh_index_cell Z R W i
  obtain ⟨a,ar,read⟩ := codes Y (bounded i ik Y cell)
  exact ⟨a,ar,fun x xr => (read x xr).trans ((cell x).trans (and_iff_right xr))⟩

#print axioms gh_union_signed_codes
#print axioms gh_union_wadge_bounded
end UltimateL.Intro.RankMarker
