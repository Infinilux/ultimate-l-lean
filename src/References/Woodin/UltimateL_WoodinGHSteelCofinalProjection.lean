import UltimateL_WoodinDerivedHCTowerReals
import UltimateL_WoodinGHSteelStationaryProjection
import YesMetaZFC.SetTheory.Stationary.CountableLimitGround

/-! # Steel DMT 6.6(c) on a fixed signed pair in the actual cofinal tower

We read its constant-class image on every real of the raw limit by
using the actual ground tree at a bounded tower stage. No cofinality
of the ordinal images, well-foundedness of the whole limit, or
identification with a prescribed ordinary collapse is used here. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
universe u v
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w m W P U b V K η L α : M.Domain} {G : M.Domain → Prop}
variable (h : Cr_context_d C w m W P U b V K η L α G)
local_alias "N" => cr_structure_l C h
local_alias "ZN" => ZFC.models_zf_l (cr_models_zfc_l C h)
local_alias "S" => Cr_stage_m Z w η

/-- Both models use the literal constant representative of the same
ground object. -/
noncomputable def ghSteelCofinalImage (x : M.Domain) : N.Domain :=
  Classical.choose (cr_image_total_l C h x)

theorem gh_steel_cofinal_image (x : M.Domain) :
    Cr_image_d C h x (ghSteelCofinalImage C h x) :=
  Classical.choose_spec (cr_image_total_l C h x)

noncomputable def ghSteelCofinalStage (s : S) :
    CountablePresentation C s.order (h.low_generic_l C s) :=
  actualTower C s.order (h.low_generic_l C s) h.omega (h.woodin _ _ s.edge) s.rank s.carrier

local_alias "j" => ghSteelCofinalImage C h
local_alias "a" => ghSteelCofinalStage C h
local_alias "D" => fun (s : S) =>
  extension_l M Z s.conditions s.relation s.conditions (fun p => M.mem p s.conditions ∧ G p)
local_alias "DS" => fun (s : S) =>
  preserves_zf_l (ct_order_l Z s.carrier s.order) Z (h.low_generic_l C s)
local_alias "k" => cr_to_high_l Z h.order h.generic w η

theorem gh_steel_cofinal_constant (s : S) (x : M.Domain) :
    cr_stage_map_l C h s ((a s).j x) = j x := by
  have left : Cr_image_d C h x (cr_stage_map_l C h s ((a s).j x)) := by
    unfold Cr_image_d
    exact (cr_stage_high_l C h s ((a s).j x)).symm ▸
      ct_factor_image_l Z s.order (h.low_generic_l C s) h.order h.generic ((a s).image x)
  exact cr_to_high_injective_l Z h.order h.generic w η
    ((ft_image_eq_l Z h.order h.generic (fun _ gp => ft_generic_point_l Z h.carrier h.generic gp)
      left (gh_steel_cofinal_image C h x)).mpr rfl)

theorem gh_steel_cofinal_baire {R : M.Domain} (real : Baire_d I w R) :
    Baire_d (kp_pair_l (ZF.modelsKP ZN)) (j w) (j R) := by
  let ρ : Env M 2 := ⟨fun i => [w,R].get i,fun _ => w⟩
  let σ : Env N 2 := image_env_l j ρ
  let φ : Formula 1 2 := baire_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)
  have closed : φ.FreeClosed := baire_m_freeClosed (𝒞 := kpair_convention_l) _ _ rfl rfl
  have truth : Formula.satisfies ρ φ := (baire_sat_l I Z.1 ρ (.bound 0) (.bound 1)).mpr real
  have moved := (cr_ground_elementary_l C h φ closed ρ σ
    (fun i => gh_steel_cofinal_image C h (ρ.bound i))).mp truth
  exact (baire_sat_l _ ZN.1 σ (.bound 0) (.bound 1)).mp moved

noncomputable def ghSteelCofinalStageHit (s : S) (Q F T : M.Domain)
    (x : N.Domain) : Prop :=
  ∃ y : (cr_stage_structure C h s).Domain, cr_stage_map_l C h s y = x ∧
    Tp_projection_d (kp_pair_l (ZF.modelsKP (DS s))) ((a s).e.map w) ((a s).e.map w)
      ((a s).e.map Q) ((a s).e.map F) ((a s).e.map T) ((a s).i.map y)

set_option maxHeartbeats 5000000 in
theorem gh_steel_cofinal_stage_row {R B κ Q F T U₀ : M.Domain}
    (pair : GroundPair Z w R B κ Q F T U₀)
    (s : S) (cover : Cr_force_cover_d (M:=M) s.conditions s.relation w Q F T U₀)
    (y : (cr_stage_structure C h s).Domain)
    (yr : (cr_stage_structure C h s).mem y ((a s).j R)) :
    let e := (a s).e.map
    let i := (a s).i.map
    let x := cr_stage_map_l C h s y
    let hit := fun t => Tp_projection_d (kp_pair_l (ZF.modelsKP (DS s)))
      (e w) (e w) (e Q) (e F) (e t) (i y)
    (hit T ↔ N.mem x (j B)) ∧ (hit U₀ ↔ ¬ N.mem x (j B)) := by
  let p := a s
  let low := h.low_generic_l C s
  have woodin := h.woodin _ _ s.edge
  have reals := countable_reals C s.order low h.omega woodin s.rank s.carrier p pair.1
  have eq := (copy_omega C s.order low h.omega woodin s.rank s.carrier p).1
  have fy : Fn0_d (p.e.map w) (p.e.map w) (p.i.map y) := eq ▸
    fn0_of_function_l (ZF.modelsKP (DS s)) ((reals.2 _).mp (p.i.mem.mpr yr))
  have signs := gh_steel_ct_pair_parameter_read C s.order low h.omega woodin s.rank s.carrier p pair cover _ fy
  have row : (D s).mem (p.i.map y) (p.i.map (p.j B)) ↔ N.mem (cr_stage_map_l C h s y) (j B) :=
    p.i.mem.trans (by
      rw [← gh_steel_cofinal_constant C h s B]
      exact (cr_stage_mem_l C h s y (p.j B)).symm)
  exact ⟨signs.1.trans row, signs.2.trans (not_congr row)⟩

set_option maxHeartbeats 5500000 in
/-- On all its real inputs, the raw image of the fixed ground set is exactly
the positive projection from the bounded tower stages. Its complement is
exactly the union of the negative projections. Every projection here is
the projection of the literal checked tree in an actual bounded forcing
extension; the stage maps and the lifted real points are not premises. -/
theorem gh_steel_cofinal_signed_union {J : Type v} (stages : J → S)
    (cofinal : ∀ s : S, ∃ i, M.MemberSubset s.height (stages i).height)
    {R B κ Q F T U₀ : M.Domain} (pair : GroundPair Z w R B κ Q F T U₀)
    (cover : ∀ i, Cr_force_cover_d (M:=M) (stages i).conditions (stages i).relation w Q F T U₀)
    {x : N.Domain} (xr : N.mem x (j R)) :
    (N.mem x (j B) ↔ ∃ i, ghSteelCofinalStageHit C h (stages i) Q F T x) ∧
    (¬ N.mem x (j B) ↔ ∃ i, ghSteelCofinalStageHit C h (stages i) Q F U₀ x) := by
  have real := gh_steel_cofinal_baire C h pair.1
  let row (i : J) (y : (cr_stage_structure C h (stages i)).Domain) :=
    gh_steel_cofinal_stage_row C h pair (stages i) (cover i) y
  have pull (i : J) {y : (cr_stage_structure C h (stages i)).Domain}
      (hy : cr_stage_map_l C h (stages i) y = x) := by
    apply (cr_stage_mem_l C h (stages i) y ((a (stages i)).j R)).mp
    rw [gh_steel_cofinal_constant C h,hy]
    exact xr
  obtain ⟨i,w₀,R₀,y,_,has,_,ey⟩ :=
    (cofinal_countable_tower_baire_union C h stages cofinal real x).mp xr
  have main := row i y (pull i ey)
  refine ⟨⟨fun hp => ⟨i,y,ey,main.1.mpr (ey.symm ▸ hp)⟩,?_⟩,
      ⟨fun hp => ⟨i,y,ey,main.2.mpr (ey.symm ▸ hp)⟩,?_⟩⟩
  · rintro ⟨i₀,y₀,eq,hp⟩
    exact eq ▸ (row i₀ y₀ (pull i₀ eq)).1.mp hp
  · rintro ⟨i₀,y₀,eq,hp⟩
    exact eq ▸ (row i₀ y₀ (pull i₀ eq)).2.mp hp

theorem gh_steel_cofinal_image_unique {x : M.Domain} {p : N.Domain}
    (im : Cr_image_d C h x p) : p = j x :=
  cr_to_high_injective_l Z h.order h.generic w η
    ((ft_image_eq_l Z h.order h.generic (fun _ gp => ft_generic_point_l Z h.carrier h.generic gp)
      im (gh_steel_cofinal_image C h x)).mpr rfl)

theorem gh_steel_cofinal_mem {x y : M.Domain} :
    N.mem (j x) (j y) ↔ M.mem x y :=
  cr_image_member_l C h (gh_steel_cofinal_image C h x) (gh_steel_cofinal_image C h y)

/-- The raw cofinal quotient preserves all natural numbers literally;
no element below its ω can be new. -/
theorem gh_steel_cofinal_nat_members (x : N.Domain) :
    N.mem x (j w) ↔ ∃ n, M.mem n w ∧ j n = x := by
  constructor
  · intro hx
    obtain ⟨s,y,rfl⟩ := cr_stage_cover_l C h x
    let p := a s
    have hwy : (cr_stage_structure C h s).mem y (p.j w) := (cr_stage_mem_l C h s y (p.j w)).mp
      ((gh_steel_cofinal_constant C h s w).symm ▸ hx)
    obtain ⟨we,fix⟩ := copy_omega C s.order (h.low_generic_l C s) h.omega
      (h.woodin _ _ s.edge) s.rank s.carrier p
    obtain ⟨n,hn,en⟩ := (p.e.full w (p.i.map y)).mp (we ▸ p.i.mem.mpr hwy)
    have eq : p.j n = y := p.i.inj ((fix ⟨n,hn⟩).trans en)
    exact ⟨n,hn,(gh_steel_cofinal_constant C h s n).symm.trans (congrArg (cr_stage_map_l C h s) eq)⟩
  · rintro ⟨n,hn,rfl⟩
    exact (gh_steel_cofinal_mem C h).mpr hn

theorem gh_steel_cofinal_entries (s : S) (a b c : (cr_stage_structure C h s).Domain) :
    Rd_entry_d (M := cr_stage_structure C h s) a b c ↔ Rd_entry_d (M := N) (cr_stage_map_l C h s a) (cr_stage_map_l C h s b)
      (cr_stage_map_l C h s c) := by
  let Zs := ZFC.models_zf_l (ft_models_zfc_l C h.omega s.rank
    (Ct_carrier_d.refines_l I s.carrier) s.order (h.low_generic_l C s))
  let σ : Env (cr_stage_structure C h s) 3 := ⟨fun i => [a,b,c].get i,fun _ => a⟩
  let τ : Env N 3 := image_env_l (cr_stage_map_l C h s) σ
  let φ : Formula 1 3 := rd_entry0_m (.bound 0) (.bound 1) (.bound 2)
  exact (rd_entry0_sat_l Zs.1 σ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((actual_cr_stage_elementary C h s φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) σ).trans
      (rd_entry0_sat_l ZN.1 τ (.bound 0) (.bound 1) (.bound 2)))

#print axioms gh_steel_cofinal_nat_members
#print axioms gh_steel_cofinal_signed_union
end UltimateL.Intro.RankMarker
