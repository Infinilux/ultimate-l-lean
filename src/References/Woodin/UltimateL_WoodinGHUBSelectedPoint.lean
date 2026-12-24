import UltimateL_WoodinGHUBDecisionOpen

/-! A point of the tower model and the old forcing select exactly
the same real in the tower extension, including at nonstandard indices. -/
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

include hw rank car in
theorem gh_ub_j_real {R : M.Domain} (real : Baire_d I w R) :
    Baire_d (kp_pair_l (ZF.modelsKP ZN)) (j w) (j R) := by
  have el : Elementary j := countable_elementary C order gen hw rank car a
  let ρ : Env M 2 := ⟨fun l => [w,R].get l,fun _ => w⟩
  exact (baire_sat_l _ ZN.1 (image_env_l j ρ) (.bound 0) (.bound 1)).mp
    ((el _ (baire_m_freeClosed _ _ rfl rfl) ρ).mp
      ((baire_sat_l I Z.1 ρ (.bound 0) (.bound 1)).mpr real))

include hw wd rank car in
set_option maxHeartbeats 1600000 in
theorem gh_ub_selected_point {R X τ Q O f : M.Domain} (pos : OpenPoset (M:=M) X τ Q O)
    (cont : Continuous (M:=M) w R X τ f) (real : Baire_d I w R)
    {x y : N.Domain} (point : N.mem x (j X)) (yr : N.mem y (j R)) (read : Rd_entry_d x y (j f))
    (g : Generic_d M Q O Q (fun p => M.mem p Q ∧ N.mem x (j p)))
    {E : Structure.{0}} (W : E.Models ZF) (k : FullMap M E) (v : FullMap E D)
    (comm : ∀ r, v.map (k.map r) = e r) {h b : E.Domain}
    (gh : ∀ z, E.mem z h ↔ ∃ p, (M.mem p Q ∧ N.mem x (j p)) ∧ k.map p=z)
    (sel : Selected (M:=E) (k.map w) (k.map R) (k.map f) h b) : v.map b=i y := by
  have el : Elementary j := countable_elementary C order gen hw rank car a
  have real' := gh_ub_j_real C order gen hw rank car a real
  have lift := Measure.lift_fn Z ZN j el cont.1
  have yr' := fn0_of_function_l (ZF.modelsKP ZN) ((real'.2 y).mp yr)
  have bf := (fe_fn_image_l W.1 ZD.1 v.map v.inj v.full _ _ _).mp sel.1
  have yf := (fe_fn_image_l ZN.1 ZD.1 i a.i.inj a.i.full _ _ _).mp yr'
  obtain ⟨fixed,fix⟩ := copy_omega C order gen hw wd rank car a
  rw [comm w] at bf
  rw [fixed] at yf
  apply Fn0_d.ext_l ZD.1 bf yf
  intro t tw
  obtain ⟨n,nw,rfl⟩ := (a.e.full w t).mp tw
  obtain ⟨d,dw,⟨p,gp,cp⟩,_⟩ := pos.generic_coordinate Z cont real g nw
  have nd : Rd_entry_d (k.map n) (k.map d) b :=
    (sel.2 _ (k.mem.mpr nw) _ (k.mem.mpr dw)).mpr
      ⟨k.map p,(gh _).mpr ⟨p,gp,rfl⟩,(constant_map Z W k).mpr cp⟩
  have vb := (image_entry_iff_l v.map v.inj v.full (KP.exists_pair (ZF.modelsKP W)) ZD.1 _ _ _).mp nd
  rw [comm n,comm d] at vb
  refine ⟨e d,vb,?_⟩
  let ρ : Env M 5 := ⟨fun l => [R,f,n,d,p].get l,fun _ => w⟩
  have cn : ConstantOn (M:=N) (j R) (j f) (j n) (j d) (j p) :=
    (constantOn_sat_l ZN.1 (image_env_l j ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      ((el _ (constantOn_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) ρ).mp
        ((constantOn_sat_l Z.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr cp))
  obtain ⟨z,zr,xz,nz⟩ := cn x gp.2
  obtain rfl := lift.2.2 _ point _ yr _ zr read xz
  have iy := (image_entry_iff_l i a.i.inj a.i.full (KP.exists_pair (ZF.modelsKP ZN)) ZD.1 _ _ _).mp nz
  rw [← show i (j n)=e n from fix ⟨n,nw⟩,← show i (j d)=e d from fix ⟨d,dw⟩]
  exact iy

#print axioms gh_ub_selected_point
end UltimateL.Intro.RankMarker
