import UltimateL_WoodinGHOrdinalTreeTrace
import UltimateL_WoodinGHUnionMartin

/-! Move the very same two ordinal trees, with their projections, up a member-full map preserving the real space. Pull AD down by absoluteness for games with moves in omega. -/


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

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable {L₀ : Structure.{0}} (Z₀ : L₀.Models ZF) (e₀ : FullMap L₀ M)
    {v₀ r₀ a₀ b₀ p₀ s₀ y₀ i₀ j₀ g₀ : L₀.Domain}
local_alias "J₀" => kp_pair_l (ZF.modelsKP Z₀)
variable (lo : Baire_d J₀ v₀ r₀) (hi : Baire_d J (e₀.map v₀) (e₀.map r₀))

include Z₀ e₀ lo hi in
theorem gh_union_ad_down (inner : Im_d e₀.map) (det : AD_d J) : AD_d J₀ := by
  obtain ⟨F,fs⟩ := ZF.fseq_space_exists_l J₀ Z₀ lo.1 v₀
  have fs' := image_fseq_l Z₀ Z e₀.map e₀.inj e₀.full lo.1 hi.1 fs
  apply (ad_iff_l J₀ Z₀.1 lo fs).mpr
  intro A ar
  exact (Wadge.det_absolute Z Z₀ inner lo fs hi A).mpr
    ((ad_iff_l J Z.1 hi fs').mp det _ ((image_subset_iff_l e₀.map e₀.inj e₀.full).mpr ar))

include Z₀ e₀ lo hi in
set_option maxHeartbeats 2400000 in
theorem gh_union_projection_up (ord : L₀.IsOrdinal p₀)
    (proj : GhOrdinaryProjection Z₀ v₀ p₀ a₀) :
    GhOrdinaryProjection Z (e₀.map v₀) (e₀.map p₀) (e₀.map a₀) := by
  obtain ⟨Q,F,T,prod,fs,tree,law⟩ := proj
  have fs' := image_fseq_l Z₀ Z e₀.map e₀.inj e₀.full lo.1 hi.1 fs
  have image : Mh_tree_d (M:=L₀) v₀ Q T ↔
      Mh_tree_d (M:=M) (e₀.map v₀) (e₀.map Q) (e₀.map T) := by
    let ρ : Env L₀ 3 := ⟨fun i => [v₀,Q,T].get i,fun _ => v₀⟩
    exact (mh_tree_sat_l Z₀.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((delta0_image_l e₀.map e₀.inj e₀.full (mh_tree_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).trans
        (mh_tree_sat_l Z.1 (image_env_l e₀.map ρ) (.bound 0) (.bound 1) (.bound 2)))
  have tree' := (mh_tree_iff_l Z hi.1 fs').mp (image.mp ((mh_tree_iff_l Z₀ lo.1 fs).mpr tree))
  refine ⟨e₀.map Q,e₀.map F,e₀.map T,image_product_l e₀.map e₀.inj e₀.full prod,fs',tree',?_⟩
  intro x fx
  obtain ⟨y,yr,rfl⟩ := (e₀.full r₀ _).mp ((hi.2 x).mpr (fn0_function_l K fx))
  have iff' := gh_ordinal_tree_projection_absolute Z₀ Z e₀ (x:=y) lo.1 ord prod fs fs' tree
  exact iff'.symm.trans ((law y (fn0_of_function_l (ZF.modelsKP Z₀) ((lo.2 y).mp yr))).trans e₀.mem.symm)

include Z₀ e₀ lo hi in
theorem gh_union_two_suslin_up (s : GhTwoSuslin Z₀ v₀ r₀ a₀) :
    GhTwoSuslin Z (e₀.map v₀) (e₀.map r₀) (e₀.map a₀) := by
  obtain ⟨ar,B,m,n,neg,om,pos,on,dual⟩ := s
  have o := @KP.kp_ord_image_l _ _ (ZF.modelsKP Z₀) K e₀.map e₀.inj e₀.full
  refine ⟨(image_subset_iff_l e₀.map e₀.inj e₀.full).mpr ar,e₀.map B,e₀.map m,e₀.map n,?_,
    o.mp om,gh_union_projection_up Z Z₀ e₀ lo hi om pos,
    o.mp on,gh_union_projection_up Z Z₀ e₀ lo hi on dual⟩
  intro y
  constructor
  · intro yb
    obtain ⟨z,zb,rfl⟩ := (e₀.full _ _).mp yb
    obtain ⟨zr,no⟩ := (neg z).mp zb
    exact ⟨e₀.mem.mpr zr,fun h => no (e₀.mem.mp h)⟩
  rintro ⟨yr,no⟩
  obtain ⟨z,zr,rfl⟩ := (e₀.full r₀ _).mp yr
  exact e₀.mem.mpr ((neg z).mpr ⟨zr,fun h => no (e₀.mem.mpr h)⟩)

include e₀ in
theorem gh_union_decoder_iff (φ : Formula 1 2) (cl : φ.FreeClosed)
    (a r y i j : L₀.Domain) :
    Rt_truth_d a r (ghTraceReal φ cl) (fun p => [y,i,j].get p) ↔
    Rt_truth_d (e₀.map a) (e₀.map r) (ghTraceReal φ cl) (fun p => [e₀.map y,e₀.map i,e₀.map j].get p) := by
  let args : Fin 3 → L₀.Domain := fun p => [y,i,j].get p
  have eq : e₀.map ∘ args = (fun p => [e₀.map y,e₀.map i,e₀.map j].get p) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))
  have hit := rt_truth_of_full_real_set e₀ (A:=a) (R:=r) (ghTraceReal φ cl) args
  rw [eq] at hit
  exact hit

#print axioms gh_union_ad_down
#print axioms gh_union_projection_up
#print axioms gh_union_two_suslin_up
#print axioms gh_union_decoder_iff
end UltimateL.Intro.RankMarker
