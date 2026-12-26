import UltimateL_WoodinSeedCutForcing
import YesMetaZFC.Model.Forcing.Collapse.WeakFinite
import YesMetaZFC.Model.Forcing.Ground.RankNames
import YesMetaZFC.Model.Forcing.Ground.NameValueRank

/-! # Read all raised ordinary-collapse reals in an actual ground rank

Use the real native quotient of an inaccessible rank, not a full copy of
the ordinary universe. The map reads exact names both ways and sends every
real of the ambient raised stage to a native real using a native name.
This is a name-and-real capture statement, not an identification of
the rank extension with the entire ambient extension. -/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem raised_rank_reads_all_real_names {θ T ω : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω θ)
    (reg : M.IsRegularCardinal I θ) (strong : M.IsStrongLimitCardinal I θ)
    (rank : V_d I θ T) (nt : Nonempty {x // M.mem x T})
    (CT : (rt_model_l T nt).Models ZF)
    {P R z : (rt_model_l T nt).Domain} (O : Cond_order_d (rt_model_l T nt) P R z)
    {G : M.Domain → Prop} (gen : Generic_d M P.val R.val z.val G) :
    let D := rt_model_l T nt
    let E := extension_l M Z P.val R.val z.val G
    let L := extension_l D CT P R z (G ∘ Subtype.val)
    ∃ (_g : Generic_d D P R z (G ∘ Subtype.val)) (j : FullMap M E) (l : FullMap D L)
      (i : FullMap L E),
      (∀ a, Gval_d M P.val R.val z.val G a (j.map a)) ∧
      (∀ a, i.map (l.map a) = j.map a.val) ∧
      (∃ Y, ∀ x, E.mem x Y ↔ ∃ y, i.map y = x) ∧
      (∀ τ x, Qval_d D P R z (G ∘ Subtype.val) τ x →
        Qval_d M P.val R.val z.val G τ.val (i.map x)) ∧
      (∀ τ : D.Domain, ∀ x, Qval_d M P.val R.val z.val G τ.val x →
        ∃ y, Qval_d D P R z (G ∘ Subtype.val) τ y ∧ i.map y = x) ∧
      let w : D.Domain := ⟨ω,ZF.v_ordinal_mem_l I Z rank above⟩
      ∀ x, Fn0_d (j.map ω) (j.map ω) x →
        ∃ (τ : D.Domain) (y : L.Domain), Fn0_d (l.map w) (l.map w) y ∧
          Qval_d D P R z (G ∘ Subtype.val) τ y ∧
          Qval_d M P.val R.val z.val G τ.val x ∧ i.map y = x := by
  intro D E L
  let e : FullMap D M := ⟨Subtype.val,fun _ _ eq => Subtype.ext eq,fun a y => by
    change M.mem y a.val ↔ ∃ b : D.Domain, M.mem b.val a.val ∧ b.val = y
    exact ⟨fun h => ⟨⟨y,v_transitive_l I rank _ a.property _ h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  have range : ∀ y, M.mem y T ↔ ∃ x, e.map x = y :=
    fun y => ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨x,eq⟩ => eq ▸ x.property⟩
  have OM := image_cond_order_l (ZF.modelsKP CT) Z.1 e.map e.inj e.full O
  let ZE := preserves_zf_l OM Z gen
  let ZL := preserves_zf_l O CT (gen.ground_pull_l (ZF.modelsKP CT) Z.1 e.map e.inj e.full)
  let J := kp_pair_l (ZF.modelsKP ZE)
  have g : Generic_d D P R z (G ∘ Subtype.val) := gen.ground_pull_l (ZF.modelsKP CT) Z.1 e.map e.inj e.full
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨j₀,jc,jf,ji⟩ := check_map_l OM Z gen hb
  let j : FullMap M E := ⟨j₀,ji,jf⟩
  have jg a := (gval_check_map_l OM Z gen hb j₀ jc a (j₀ a)).mpr rfl
  obtain ⟨p,hp⟩ := g.inhabited
  obtain ⟨l₀,lc,lf,li⟩ := check_map_l O CT g hp
  let l : FullMap D L := ⟨l₀,li,lf⟩
  have lg a := (gval_check_map_l O CT g hp l₀ lc a (l₀ a)).mpr rfl
  obtain ⟨i,U,ran,comm,values⟩ := common_set_lift_of_set_range CT Z e O gen range l.map lg j.map jg
  have reflect (τ : D.Domain) {x : E.Domain} (tx : Qval_d M P.val R.val z.val G τ.val x) :
      ∃ y, Qval_d D P R z (G ∘ Subtype.val) τ y ∧ i.map y = x := by
    obtain ⟨S,sT,ts,ss⟩ := np_small_support_l Z rank reg.isLimitOrdinal τ.property (qval_name_l tx)
    let s : D.Domain := ⟨S,sT⟩
    have n : Name_d D P τ :=
      ⟨s,ts,(image_supp_l (ZF.modelsKP CT) Z.1 e.map e.inj e.full).mpr ss⟩
    obtain ⟨y,ty⟩ := name_value_l (R:=R) (z:=z) (U:=G ∘ Subtype.val) n
    exact ⟨y,ty,qval_unique_l (values τ y ty) tx⟩
  obtain ⟨μ,μθ,ss⟩ := ZFC.inaccessible_member_small_l C hw above reg strong rank P.property
  have r := small_regular_l OM C gen hw above μθ ss hb j₀ ji jf jc reg
  obtain ⟨Y,hY⟩ := ZF.v_exists_l J ZE r.isCardinal.1
  have hwE := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZE) hw
  obtain ⟨V,space⟩ := baire_exists_l J ZE hwE
  have wV := ZF.v_ordinal_mem_l J ZE hY (j.mem.mpr above)
  have VV := ZF.v_function_space_mem_l J ZE hY r.isLimitOrdinal wV (fun _ h => h) space.2
  refine ⟨g,j,l,i,jg,comm,⟨U,ran⟩,values,fun τ _ => reflect τ,?_⟩
  intro w x real
  have xm := (space.2 x).mpr (fn0_function_l (ZF.modelsKP ZE) real)
  have xY := v_transitive_l J hY _ VV _ xm
  obtain ⟨τ,τT,tx⟩ := rank_name_cover_l C hw above reg strong rank P.property OM gen hb j₀ ji jf jc hY x xY
  obtain ⟨y,ty,out⟩ := reflect ⟨τ,τT⟩ tx
  have native : Fn0_d (l.map w) (l.map w) y :=
    (image_fn0_weak_iff_l (ZF.modelsKP ZL) ZE.1 i.map i.inj i.full).mpr
      (by simpa only [comm,out] using real)
  exact ⟨⟨τ,τT⟩,y,native,ty,tx,out⟩

#print axioms raised_rank_reads_all_real_names
end UltimateL.Intro.WeakCollapse
