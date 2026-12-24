import UltimateL_WoodinGHUBSelectedPoint

/-! Two-sided absoluteness of a comparison row, requiring only fixation
of the ordinal height and of the particular representing tree. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate GhUBTreeShape / ghUBTreeShape_m (w κ Q F T) in M using Z,Z.1,K,I :=
  ⟪KP.ord0_sat_l(κ) ∧ Formula.satisfies_isCartesianProduct_iff(Q,w,κ) ∧
    fseq_space_sat_l(w,Q,F) ∧ tree_sat_l(F,T)⟫

theorem gh_ub_tree_shape_image {N : Structure.{0}} (W : N.Models ZF) (k : FullMap M N)
    {w κ Q F T : M.Domain} (hw : M.IsOmega w) (sh : GhUBTreeShape Z w κ Q F T) :
    GhUBTreeShape W (k.map w) (k.map κ) (k.map Q) (k.map F) (k.map T) :=
  ⟨image_ordinal_l k.map k.inj k.full Z.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP W)) sh.1,
    image_product_l k.map k.inj k.full sh.2.1,
    image_fseq_l Z W k.map k.inj k.full hw (image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP W) hw) sh.2.2.1,
    image_tree_l k.map k.inj k.full sh.2.2.2⟩

theorem gh_ub_tree_shape_elementary {N : Structure.{0}} (W : N.Models ZF) {j : M.Domain → N.Domain}
    (el : Elementary j) {w κ Q F T : M.Domain} (sh : GhUBTreeShape Z w κ Q F T) :
    GhUBTreeShape W (j w) (j κ) (j Q) (j F) (j T) := by
  let ρ : Env M 5 := ⟨fun l => [w,κ,Q,F,T].get l,fun _ => w⟩
  exact (ghUBTreeShape_sat_l W (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    ((el _ (ghUBTreeShape_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).mp
      ((ghUBTreeShape_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr sh))

theorem gh_ub_tree_shape_unique {w κ Q F T Q' F' T' : M.Domain}
    (s : GhUBTreeShape Z w κ Q F T) (t : GhUBTreeShape Z w κ Q' F' T') : Q=Q' ∧ F=F' := by
  have eq := Z.1.eq_of_same_members Q Q' fun x => (s.2.1 x).trans (t.2.1 x).symm
  subst Q'
  exact ⟨rfl,Z.1.eq_of_same_members F F' fun x => (s.2.2.1 x).trans (t.2.2.1 x).symm⟩

theorem gh_ub_row_elementary {N : Structure.{0}} (W : N.Models ZF) {j : M.Domain → N.Domain}
    (el : Elementary j) {w R Q F T n A : M.Domain} (row : GhUBLeftScaleRow Z w R Q F T n A) :
    GhUBLeftScaleRow W (j w) (j R) (j Q) (j F) (j T) (j n) (j A) := by
  let ρ : Env M 7 := ⟨fun l => [w,R,Q,F,T,n,A].get l,fun _ => w⟩
  exact (ghUBLeftScaleRow_sat_l W (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mp
    ((el _ (ghUBLeftScaleRow_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl) ρ).mp
      ((ghUBLeftScaleRow_sat_l Z ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).mpr row))

end UltimateL.Intro.RankMarker
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable {w δ V P U : M.Domain} {G : M.Domain → Prop}
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P U P G)
    (hw : M.IsOmega w) (wd : Woodin_d I δ) (rank : V_d I δ V) (car : Ct_carrier_d I w V P)
    (a : CountablePresentation C order gen)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I car) order gen)
local_alias "D" => extension_l M Z P U P G
local_alias "ZD" => preserves_zf_l (ct_order_l Z car order) Z gen
local_alias "e" => a.e.map
local_alias "j" => a.j
local_alias "i" => a.i.map

include hw wd rank car in
set_option maxHeartbeats 2200000 in
theorem gh_ub_tower_agree {R κ Q F T n A : M.Domain} (real : Baire_d I w R)
    (sh : GhUBTreeShape Z w κ Q F T) (nw : M.mem n w) (row : GhUBLeftScaleRow Z w R Q F T n A)
    (height : i (j κ) = e κ) (tree : i (j T) = e T) {y : N.Domain} (yr : N.mem y (j R))
    {E : Structure.{0}} (CE : E.Models ZFC) (k : FullMap M E) (v : FullMap E D)
    (comm : ∀ r, v.map (k.map r) = e r) {b : E.Domain} (bf : Fn0_d (k.map w) (k.map w) b)
    (same : v.map b=i y) :
    GhUBCompare (ZFC.models_zf_l CE) (k.map w) (k.map Q) (k.map F) (k.map T) (k.map n) b ↔
      N.mem y (j A) := by
  let W := ZFC.models_zf_l CE
  have el : Elementary j := countable_elementary C order gen hw rank car a
  have rn := gh_ub_j_real C order gen hw rank car a real
  have yn := fn0_of_function_l (ZF.modelsKP ZN) ((rn.2 y).mp yr)
  have hn := gh_ub_tree_shape_elementary Z ZN el sh
  have he := gh_ub_tree_shape_image Z W k hw sh
  have ew := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP W) hw
  have pts r (rg : G r) : ∃ x, M.mem x r := by
    obtain ⟨_,_,_,_,stat⟩ := ((car r).mp (gen.proper r rg).1).1
    exact stat.2.2.1
  have jnw := (ft_image_member_l Z order gen pts (a.image n) (a.image w)).mpr nw
  have up := gh_ub_compare_transport W ZD v ew (ZFC.dc_l _ CE ew) bf (k.mem.mpr nw)
    he.1 he.2.1 he.2.2.1 he.2.2.2
  have down := gh_ub_compare_transport ZN ZD a.i rn.1
    (ZFC.dc_l _ (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I car) order gen) rn.1)
    yn jnw hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  obtain ⟨fw,fix⟩ := copy_omega C order gen hw wd rank car a
  have fn : i (j n)=e n := fix ⟨n,nw⟩
  have st := gh_ub_tree_shape_image ZN ZD a.i rn.1 hn
  rw [fw,height] at st
  obtain ⟨fq,ff⟩ := gh_ub_tree_shape_unique ZD st (gh_ub_tree_shape_image Z ZD a.e hw sh)
  rw [fw,fq,ff,tree,fn] at down
  rw [comm w,comm Q,comm F,comm T,comm n,same] at up
  have read := gh_ub_row_elementary Z ZN el row y
  exact (up.trans down.symm).trans ⟨fun cmp => read.mpr ⟨yr,cmp⟩,fun h => (read.mp h).2⟩

#print axioms gh_ub_tower_agree
end UltimateL.Intro.RankMarker
